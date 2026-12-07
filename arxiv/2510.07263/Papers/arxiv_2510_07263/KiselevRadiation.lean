module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Sauvik Sen,
   "Painlevé-Gullstrand coordinates for Kiselev black holes", arXiv:2510.07263,
   https://arxiv.org/abs/2510.07263. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Bijan Bagchi and Sauvik Sen, "Painlevé-Gullstrand coordinates for Kiselev black holes",
arXiv:2510.07263v2, https://arxiv.org/abs/2510.07263
(J. Theor. Exp. Appl. Phys. 2(3), 01-14, 2026).
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, theorems, and proofs translated and formalized in Lean 4;
no endorsement by or affiliation with the original authors or copyright holders is implied.
See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2510_07263.PainleveGullstrand

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Charged Kiselev Black Holes in Painlevé–Gullstrand Coordinates: Radiation Sector

Formalization of Subsection 2.1 of Bijan Bagchi and Sauvik Sen,
*"Painlevé-Gullstrand coordinates for Kiselev black holes"* (`arXiv:2510.07263v2`), covering the
radiation-dominated ($\omega = 1/3$) electrically charged Kiselev black hole in both conventional
and modified Painlevé–Gullstrand coordinates and connecting it to the general ADM /
Painlevé–Gullstrand metric geometry in `Papers.«arxiv-2510.07263».PainleveGullstrand`.

## Main declarations

- **Radiation-dominated Kiselev lapse (`\label{f_rad_equation}`)**:
  - `kiselevRadLapse`, `kiselevRadLapse_def`, `kiselevLapse_one_third_eq_radLapse`,
    `kiselevRadLapse_zero_alpha`, `kiselevRadLapse_schwarzschild`, `kiselevRadLapse_eq_div_sq`:
    radiation lapse $f_{\mathrm{rad}}(r) = 1 - 2M/r + (Q^2 - \alpha)/r^2$, its exact specialization
    from `kiselevLapse M Q α (1 / 3) r` on $(0, \infty)$, and its Reissner–Nordström ($\alpha = 0$)
    and Schwarzschild ($Q = \alpha = 0$) reductions.
- **Conventional and modified Painlevé–Gullstrand coordinates & 4D metric bridges**:
  - `kiselevRadShiftSq`, `kiselevRadShiftSq_def`, `kiselevRadShift`, `kiselevRadShift_def`,
    `one_sub_kiselevRadShiftSq`, `kiselevRadShiftSq_eq_one_sub_lapse`, `kiselevRadShift_sq`,
    `one_sub_kiselevRadShift_sq`: conventional Painlevé–Gullstrand shift velocity
    ($\mathcal{N} = 1$) and lapse relation $1 - v^2(r) = f_{\mathrm{rad}}(r)$.
  - `kiselevRadModLapseSq`, `kiselevRadModLapseSq_def`, `kiselevRadModLapseSq_zero`,
    `kiselevRadModShiftSq`, `kiselevRadModShiftSq_def`, `kiselevRadModShift`,
    `kiselevRadModShift_def`, `kiselevRadModShiftSq_zero`, `kiselevRadModShift_zero`,
    `kiselevRadModShift_sq`, `kiselevRadModShiftSq_eq_mul_shiftSq_add`,
    `kiselevRadModShiftSq_eq_mul_sub_lapse`, `kiselevRadModLapseSq_sub_div_eq_lapse`:
    deformed Painlevé–Gullstrand lapse $\mathcal{N}^2 = 1 + \lambda$, shift velocity
    $v_{\mathrm{mod}}(r)$, and static lapse recovery
    $f_{\mathrm{rad}} = \mathcal{N}^2 - v^2 / \mathcal{N}^2$.
  - `pgTimeShift_kiselevRadModShift_eq_staticSphereMetric`, `det_pgMetric_kiselevRadModShift`:
    pullback of `pgMetric` by `pgTimeShiftMatrix` to `staticSphereMetric (kiselevRadLapse M Q α r)`
    away from horizons, and horizon-regular determinant $\det g_{\mathrm{PG}} = -r^4 \sin^2\theta$.
- **Inner and outer radiation horizons (`\label{horizon_rad}`)**:
  - `kiselevRadOuterHorizon`, `kiselevRadOuterHorizon_def`, `kiselevRadInnerHorizon`,
    `kiselevRadInnerHorizon_def`, `kiselevRadLapse_eq_zero_iff`,
    `kiselevRadLapse_pos_of_discriminant_neg`, `kiselevRadInnerHorizon_le_outerHorizon`,
    `kiselevRadInnerHorizon_lt_outerHorizon`, `kiselevRadOuterHorizon_eq_of_extremal`,
    `kiselevRadInnerHorizon_eq_of_extremal`, `kiselevRadOuterHorizon_eq_innerHorizon_iff`,
    `kiselevRadInnerHorizon_pos`, `kiselevRadOuterHorizon_pos`,
    `kiselevRadOuterHorizon_add_innerHorizon`, `kiselevRadOuterHorizon_mul_innerHorizon`,
    `kiselevRadHorizon_harmonic_ratio`, `kiselevRadOuterHorizon_sub_innerHorizon`,
    `kiselevRadHorizon_gap_strictMono_alpha`:
    exact horizon root equivalence, sub-extremal and extremal horizon ordering, positivity,
    Vieta identities, harmonic barrier ratio, and strict widening of the horizon gap $r_+ - r_-$
    with respect to $\alpha$.
- **Extremum radius $r_0$, global extrema, $\lambda$-domain, and benchmarks (`\label{r0_rad}`)**:
  - `kiselevRadMinRadius`, `kiselevRadMinRadius_def`, `kiselevRadMinRadius_pos`,
    `kiselevRadLapse_eq_sub_sq`, `kiselevRadLapse_minRadius`, `kiselevRadLapse_minRadius_le`,
    `kiselevRadLapse_minRadius_lt`, `isMinOn_kiselevRadLapse_Ioi`,
    `isLeast_kiselevRadLapse_image_Ioi`, `kiselevRadInnerHorizon_lt_minRadius_lt_outerHorizon`,
    `kiselevRadModShiftSq_minRadius`, `kiselevRadModShift_peak`,
    `kiselevRadModShift_peak_minRadius`, `kiselevRadModShift_le_peak`,
    `isMaxOn_kiselevRadModShift_Ioi`, `kiselevRadModShift_lt_peak`,
    `kiselevRadLambdaPosSet`, `kiselevRadLambdaUpperBranch`, `kiselevRadLambdaNegSet`,
    `kiselevRadLambdaLowerBranch`, `kiselevRadLambdaDomain`, `mem_kiselevRadLambdaDomain_iff`,
    `kiselevRadModShiftSq_minRadius_pos_iff`,
    `kiselevRadModShiftSq_minRadius_pos_iff_mem_lambdaDomain`,
    `kiselevRadModShiftSq_minRadius_nonneg_iff`, `kiselevRadModShift_strictMono_lambda`,
    `kiselevRadModShift_peak_strictMono_lambda`:
    square-completion identity, global minimum of $f_{\mathrm{rad}}(r)$ at $r_0 = (Q^2 - \alpha)/M$,
    sub-extremal bracketing $r_- < r_0 < r_+$, global peak of $v_{\mathrm{mod}}(r)$ at $r_0$,
    real-radicand domain $(A \cap B) \cup (C \cap D)$, and strict monotonicity in $\lambda$.
  - `kiselevRadMinRadius_benchmark_zero`, `kiselevRadMinRadius_benchmark_half`,
    `kiselevRadLapse_benchmark_zero`, `kiselevRadLapse_benchmark_half`,
    `kiselevRadHorizon_benchmark_zero`, `kiselevRadHorizon_benchmark_half`,
    `kiselevRadModShift_peak_benchmark_zero`, `kiselevRadModShift_peak_benchmark_half`:
    exact benchmark evaluations at $M = 1$, $Q = 3/4$, $\alpha \in \{0, 1/2\}$.
- **Horizon reality condition discrepancy (`arXiv:2510.07263v2`, Subsection 2.1, line 168)**:
  - `exists_pos_kiselevRadLapse_eq_zero_iff`, `erratum_horizon_reality_counterexample_abs`,
    `erratum_horizon_reality_counterexample_abs_pos_charge`,
    `erratum_horizon_reality_counterexample_mass`,
    `erratum_horizon_reality_counterexample_converse`,
    `erratum_horizon_reality_not_necessary`,
    `erratum_horizon_reality_not_necessary_pos_charge`,
    `erratum_horizon_reality_not_sufficient`:
    repaired positive-horizon existence equivalence and refutation of both directions of the stated
    condition $M \ge Q^2 - \alpha$ and $|Q| \ge \alpha$, including positively charged
    counterexamples $(1, 1/4, 1/2)$, $(2, 2, 1/2)$, and $(3/5, 4/5, 1/20)$.

All declarations live strictly inside `namespace Papers.«arxiv-2510.07263»`, built on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2510_07263

/-! ### 1. Radiation-Dominated Kiselev Lapse (`ω = 1 / 3`) -/

/-- Metric lapse function `f_rad(r) = 1 - 2M / r + (Q^2 - α) / r^2` of the radiation-dominated
(`ω = 1 / 3`) charged Kiselev black hole. -/
noncomputable def kiselevRadLapse (M Q α r : ℝ) : ℝ :=
  1 - 2 * M / r + (Q ^ 2 - α) / r ^ 2

/-- Definitional unfolding of `kiselevRadLapse`. -/
theorem kiselevRadLapse_def (M Q α r : ℝ) :
    kiselevRadLapse M Q α r = 1 - 2 * M / r + (Q ^ 2 - α) / r ^ 2 := rfl

/-- For `0 < r`, the general charged Kiselev lapse `kiselevLapse` at `ω = 1 / 3` equals
`kiselevRadLapse`. -/
theorem kiselevLapse_one_third_eq_radLapse (M Q α : ℝ) {r : ℝ} (hr : 0 < r) :
    kiselevLapse M Q α (1 / 3) r = kiselevRadLapse M Q α r := by
  rw [kiselevLapse_one_third M Q α hr, kiselevRadLapse_def]

/-- Reduction of the radiation Kiselev lapse to the Reissner–Nordström lapse when `α = 0`. -/
@[simp, grind =]
theorem kiselevRadLapse_zero_alpha (M Q r : ℝ) :
    kiselevRadLapse M Q 0 r = 1 - 2 * M / r + Q ^ 2 / r ^ 2 := by
  rw [kiselevRadLapse_def, sub_zero]

/-- Reduction of the radiation Kiselev lapse to the Schwarzschild lapse when `Q = 0` and
`α = 0`. -/
theorem kiselevRadLapse_schwarzschild (M r : ℝ) :
    kiselevRadLapse M 0 0 r = 1 - 2 * M / r := by
  simp

/-- Common-denominator rational representation of `kiselevRadLapse` for `r ≠ 0`. -/
theorem kiselevRadLapse_eq_div_sq {M Q α r : ℝ} (hr : r ≠ 0) :
    kiselevRadLapse M Q α r = (r ^ 2 - 2 * M * r + (Q ^ 2 - α)) / r ^ 2 := by
  rw [kiselevRadLapse_def]
  field_simp

/-! ### 2. Conventional and Modified Painlevé–Gullstrand Shift and Metric Bridges -/

/-- Squared shift velocity `v^2(r) = 2M / r - (Q^2 - α) / r^2` in conventional
Painlevé–Gullstrand coordinates (`𝒩 = 1`) for the radiation-dominated charged Kiselev black
hole. -/
noncomputable def kiselevRadShiftSq (M Q α r : ℝ) : ℝ :=
  2 * M / r - (Q ^ 2 - α) / r ^ 2

/-- Definitional unfolding of `kiselevRadShiftSq`. -/
theorem kiselevRadShiftSq_def (M Q α r : ℝ) :
    kiselevRadShiftSq M Q α r = 2 * M / r - (Q ^ 2 - α) / r ^ 2 := rfl

/-- Shift velocity `v(r) = √(2M / r - (Q^2 - α) / r^2)` in conventional Painlevé–Gullstrand
coordinates (`𝒩 = 1`) for the radiation-dominated charged Kiselev black hole. -/
noncomputable def kiselevRadShift (M Q α r : ℝ) : ℝ :=
  Real.sqrt (kiselevRadShiftSq M Q α r)

/-- Definitional unfolding of `kiselevRadShift`. -/
theorem kiselevRadShift_def (M Q α r : ℝ) :
    kiselevRadShift M Q α r = Real.sqrt (kiselevRadShiftSq M Q α r) := rfl

/-- Fundamental ADM lapse-shift identity `1 - v^2(r) = f_rad(r)` in conventional
Painlevé–Gullstrand coordinates. -/
@[simp, grind =]
theorem one_sub_kiselevRadShiftSq (M Q α r : ℝ) :
    1 - kiselevRadShiftSq M Q α r = kiselevRadLapse M Q α r := by
  rw [kiselevRadShiftSq_def, kiselevRadLapse_def]
  ring

/-- Expression of the conventional Painlevé–Gullstrand squared shift as `1 - f_rad(r)`. -/
theorem kiselevRadShiftSq_eq_one_sub_lapse (M Q α r : ℝ) :
    kiselevRadShiftSq M Q α r = 1 - kiselevRadLapse M Q α r := by
  rw [kiselevRadShiftSq_def, kiselevRadLapse_def]
  ring

/-- Square of `kiselevRadShift` on its nonnegative domain. -/
@[simp, grind =]
theorem kiselevRadShift_sq {M Q α r : ℝ} (h : 0 ≤ kiselevRadShiftSq M Q α r) :
    kiselevRadShift M Q α r ^ 2 = kiselevRadShiftSq M Q α r := by
  rw [kiselevRadShift_def, Real.sq_sqrt h]

/-- Static lapse recovery `1 - v(r)^2 = f_rad(r)` on the nonnegative shift domain. -/
theorem one_sub_kiselevRadShift_sq {M Q α r : ℝ} (h : 0 ≤ kiselevRadShiftSq M Q α r) :
    1 - kiselevRadShift M Q α r ^ 2 = kiselevRadLapse M Q α r := by
  rw [kiselevRadShift_sq h, one_sub_kiselevRadShiftSq]

/-- Squared ADM lapse function `𝒩^2 = 1 + lam` in modified Painlevé–Gullstrand coordinates. -/
def kiselevRadModLapseSq (lam : ℝ) : ℝ :=
  1 + lam

/-- Definitional unfolding of `kiselevRadModLapseSq`. -/
theorem kiselevRadModLapseSq_def (lam : ℝ) :
    kiselevRadModLapseSq lam = 1 + lam := rfl

/-- Reduction of the modified Painlevé–Gullstrand lapse squared to `1` at `lam = 0`. -/
@[simp, grind =]
theorem kiselevRadModLapseSq_zero : kiselevRadModLapseSq 0 = 1 := by
  rw [kiselevRadModLapseSq_def, add_zero]

/-- Squared shift velocity `v_mod^2(r) = (1 + lam) * (2M / r - (Q^2 - α) / r^2 + lam)` in
modified Painlevé–Gullstrand coordinates for the radiation-dominated charged Kiselev black
hole. -/
noncomputable def kiselevRadModShiftSq (M Q α lam r : ℝ) : ℝ :=
  (1 + lam) * (2 * M / r - (Q ^ 2 - α) / r ^ 2 + lam)

/-- Definitional unfolding of `kiselevRadModShiftSq`. -/
theorem kiselevRadModShiftSq_def (M Q α lam r : ℝ) :
    kiselevRadModShiftSq M Q α lam r = (1 + lam) * (2 * M / r - (Q ^ 2 - α) / r ^ 2 + lam) := rfl

/-- Shift velocity `v_mod(r) = √((1 + lam) * (2M / r - (Q^2 - α) / r^2 + lam))` in modified
Painlevé–Gullstrand coordinates. -/
noncomputable def kiselevRadModShift (M Q α lam r : ℝ) : ℝ :=
  Real.sqrt (kiselevRadModShiftSq M Q α lam r)

/-- Definitional unfolding of `kiselevRadModShift`. -/
theorem kiselevRadModShift_def (M Q α lam r : ℝ) :
    kiselevRadModShift M Q α lam r = Real.sqrt (kiselevRadModShiftSq M Q α lam r) := rfl

/-- Reduction of the modified Painlevé–Gullstrand squared shift to the conventional one at
`lam = 0`. -/
@[simp, grind =]
theorem kiselevRadModShiftSq_zero (M Q α r : ℝ) :
    kiselevRadModShiftSq M Q α 0 r = kiselevRadShiftSq M Q α r := by
  rw [kiselevRadModShiftSq_def, kiselevRadShiftSq_def]
  ring

/-- Reduction of the modified Painlevé–Gullstrand shift to the conventional shift at `lam = 0`. -/
@[simp, grind =]
theorem kiselevRadModShift_zero (M Q α r : ℝ) :
    kiselevRadModShift M Q α 0 r = kiselevRadShift M Q α r := by
  rw [kiselevRadModShift_def, kiselevRadModShiftSq_zero, kiselevRadShift_def]

/-- Square of `kiselevRadModShift` on its nonnegative radicand domain. -/
@[simp, grind =]
theorem kiselevRadModShift_sq {M Q α lam r : ℝ} (h : 0 ≤ kiselevRadModShiftSq M Q α lam r) :
    kiselevRadModShift M Q α lam r ^ 2 = kiselevRadModShiftSq M Q α lam r := by
  rw [kiselevRadModShift_def, Real.sq_sqrt h]

/-- Expression of the modified squared shift in terms of the conventional squared shift. -/
theorem kiselevRadModShiftSq_eq_mul_shiftSq_add (M Q α lam r : ℝ) :
    kiselevRadModShiftSq M Q α lam r = (1 + lam) * (kiselevRadShiftSq M Q α r + lam) := by
  rw [kiselevRadModShiftSq_def, kiselevRadShiftSq_def]

/-- Expression of the modified squared shift in terms of `1 + lam` and `kiselevRadLapse`. -/
theorem kiselevRadModShiftSq_eq_mul_sub_lapse (M Q α lam r : ℝ) :
    kiselevRadModShiftSq M Q α lam r = (1 + lam) * (1 + lam - kiselevRadLapse M Q α r) := by
  rw [kiselevRadModShiftSq_def, kiselevRadLapse_def]
  ring

/-- Static metric lapse recovery `𝒩^2 - v_mod^2(r) / 𝒩^2 = f_rad(r)` for `lam ≠ -1`. -/
theorem kiselevRadModLapseSq_sub_div_eq_lapse (M Q α : ℝ) {lam : ℝ} (hlam : lam ≠ -1) (r : ℝ) :
    kiselevRadModLapseSq lam - kiselevRadModShiftSq M Q α lam r / kiselevRadModLapseSq lam =
      kiselevRadLapse M Q α r := by
  rw [kiselevRadModLapseSq_def, kiselevRadModShiftSq_eq_mul_sub_lapse]
  have hne : 1 + lam ≠ 0 := fun h ↦ hlam (by linarith)
  field_simp
  ring

/-- Pulling back the 4D modified Painlevé–Gullstrand metric `pgMetric` with lapse `√(1 + lam)` and
shift `kiselevRadModShift M Q α lam r` by `pgTimeShiftMatrix` recovers the static diagonal metric
`staticSphereMetric (kiselevRadLapse M Q α r) r θ` away from horizons `f_rad(r) = 0`. -/
theorem pgTimeShift_kiselevRadModShift_eq_staticSphereMetric {M Q α lam r θ : ℝ}
    (hlam : -1 < lam) (hv : 0 ≤ kiselevRadModShiftSq M Q α lam r)
    (hf : kiselevRadLapse M Q α r ≠ 0) :
    (pgTimeShiftMatrix (kiselevRadModShift M Q α lam r /
        ((1 + lam) ^ 2 - kiselevRadModShift M Q α lam r ^ 2)))ᵀ *
      pgMetric (Real.sqrt (1 + lam)) (kiselevRadModShift M Q α lam r) r θ *
      pgTimeShiftMatrix (kiselevRadModShift M Q α lam r /
        ((1 + lam) ^ 2 - kiselevRadModShift M Q α lam r ^ 2)) =
    staticSphereMetric (kiselevRadLapse M Q α r) r θ := by
  have h1lam : 0 < 1 + lam := by linarith
  have hN : Real.sqrt (1 + lam) ≠ 0 := (Real.sqrt_pos.mpr h1lam).ne'
  have hN2 : Real.sqrt (1 + lam) ^ 2 = 1 + lam := Real.sq_sqrt h1lam.le
  have hN4 : Real.sqrt (1 + lam) ^ 4 = (1 + lam) ^ 2 := by
    calc Real.sqrt (1 + lam) ^ 4 = (Real.sqrt (1 + lam) ^ 2) ^ 2 := by ring
      _ = (1 + lam) ^ 2 := by rw [hN2]
  have hlapse :
      Real.sqrt (1 + lam) ^ 2 -
        kiselevRadModShift M Q α lam r ^ 2 / Real.sqrt (1 + lam) ^ 2 =
        kiselevRadLapse M Q α r := by
    rw [hN2, kiselevRadModShift_sq hv, ← kiselevRadModLapseSq_def]
    exact kiselevRadModLapseSq_sub_div_eq_lapse M Q α (by linarith) r
  have hpull := pgTimeShift_pgMetric_eq_staticSphereMetric (N := Real.sqrt (1 + lam))
    (v := kiselevRadModShift M Q α lam r) (r := r) (θ := θ) hN (hlapse.symm ▸ hf)
  rwa [hN4, hlapse] at hpull

/-- Horizon-regular determinant `det g_PG = -(r^4 sin^2 θ)` of the 4D modified Painlevé–Gullstrand
metric in the radiation sector for `-1 < lam`, holding everywhere including at the inner and outer
horizons `kiselevRadInnerHorizon M Q α` and `kiselevRadOuterHorizon M Q α`. -/
theorem det_pgMetric_kiselevRadModShift {lam : ℝ} (hlam : -1 < lam) (M Q α r θ : ℝ) :
    (pgMetric (Real.sqrt (1 + lam)) (kiselevRadModShift M Q α lam r) r θ).det =
      -(r ^ 4 * Real.sin θ ^ 2) :=
  det_pgMetric (Real.sqrt_pos.mpr (by linarith)).ne' (kiselevRadModShift M Q α lam r) r θ

/-! ### 3. Inner and Outer Radiation Horizons and Reality Discriminant -/

/-- Outer horizon `r₊ = M + √(M^2 - (Q^2 - α))` of the radiation-dominated charged Kiselev
black hole. -/
noncomputable def kiselevRadOuterHorizon (M Q α : ℝ) : ℝ :=
  M + Real.sqrt (M ^ 2 - (Q ^ 2 - α))

/-- Definitional unfolding of `kiselevRadOuterHorizon`. -/
theorem kiselevRadOuterHorizon_def (M Q α : ℝ) :
    kiselevRadOuterHorizon M Q α = M + Real.sqrt (M ^ 2 - (Q ^ 2 - α)) := rfl

/-- Inner horizon `r₋ = M - √(M^2 - (Q^2 - α))` of the radiation-dominated charged Kiselev
black hole. -/
noncomputable def kiselevRadInnerHorizon (M Q α : ℝ) : ℝ :=
  M - Real.sqrt (M ^ 2 - (Q ^ 2 - α))

/-- Definitional unfolding of `kiselevRadInnerHorizon`. -/
theorem kiselevRadInnerHorizon_def (M Q α : ℝ) :
    kiselevRadInnerHorizon M Q α = M - Real.sqrt (M ^ 2 - (Q ^ 2 - α)) := rfl

/-- Exact horizon root characterization: for `r ≠ 0` and `0 ≤ M^2 - (Q^2 - α)`,
`f_rad(r) = 0` if and only if `r = r₊` or `r = r₋`. -/
theorem kiselevRadLapse_eq_zero_iff {M Q α r : ℝ} (hr : r ≠ 0)
    (hΔ : 0 ≤ M ^ 2 - (Q ^ 2 - α)) :
    kiselevRadLapse M Q α r = 0 ↔
      r = kiselevRadOuterHorizon M Q α ∨ r = kiselevRadInnerHorizon M Q α := by
  rw [kiselevRadLapse_eq_div_sq hr, kiselevRadOuterHorizon_def, kiselevRadInnerHorizon_def]
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  rw [div_eq_zero_iff, or_iff_left hr2]
  set s : ℝ := Real.sqrt (M ^ 2 - (Q ^ 2 - α))
  have hs : s ^ 2 = M ^ 2 - (Q ^ 2 - α) := Real.sq_sqrt hΔ
  have hfac :
      r ^ 2 - 2 * M * r + (Q ^ 2 - α) = (r - (M + s)) * (r - (M - s)) := by
    nlinarith
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- In the naked-singularity regime `M^2 - (Q^2 - α) < 0`, `f_rad(r) > 0` for all `r ≠ 0`. -/
theorem kiselevRadLapse_pos_of_discriminant_neg {M Q α r : ℝ} (hr : r ≠ 0)
    (hΔ : M ^ 2 - (Q ^ 2 - α) < 0) :
    0 < kiselevRadLapse M Q α r := by
  rw [kiselevRadLapse_eq_div_sq hr]
  have hnum : 0 < r ^ 2 - 2 * M * r + (Q ^ 2 - α) := by
    have hsq : 0 ≤ (r - M) ^ 2 := sq_nonneg (r - M)
    linarith
  exact div_pos hnum (sq_pos_of_ne_zero hr)

/-- Non-strict ordering `r₋ ≤ r₊` between the inner and outer radiation horizons. -/
theorem kiselevRadInnerHorizon_le_outerHorizon (M Q α : ℝ) :
    kiselevRadInnerHorizon M Q α ≤ kiselevRadOuterHorizon M Q α := by
  rw [kiselevRadInnerHorizon_def, kiselevRadOuterHorizon_def]
  linarith [Real.sqrt_nonneg (M ^ 2 - (Q ^ 2 - α))]

/-- Strict ordering `r₋ < r₊` between the inner and outer radiation horizons in the
sub-extremal regime `Q^2 - α < M^2`. -/
theorem kiselevRadInnerHorizon_lt_outerHorizon {M Q α : ℝ} (hΔ : Q ^ 2 - α < M ^ 2) :
    kiselevRadInnerHorizon M Q α < kiselevRadOuterHorizon M Q α := by
  rw [kiselevRadInnerHorizon_def, kiselevRadOuterHorizon_def]
  have hs : 0 < Real.sqrt (M ^ 2 - (Q ^ 2 - α)) := Real.sqrt_pos.mpr (sub_pos.mpr hΔ)
  linarith

/-- Outer horizon equals `M` in the extremal case `M^2 = Q^2 - α`. -/
theorem kiselevRadOuterHorizon_eq_of_extremal {M Q α : ℝ} (hΔ : M ^ 2 = Q ^ 2 - α) :
    kiselevRadOuterHorizon M Q α = M := by
  rw [kiselevRadOuterHorizon_def, hΔ, sub_self, Real.sqrt_zero, add_zero]

/-- Inner horizon equals `M` in the extremal case `M^2 = Q^2 - α`. -/
theorem kiselevRadInnerHorizon_eq_of_extremal {M Q α : ℝ} (hΔ : M ^ 2 = Q ^ 2 - α) :
    kiselevRadInnerHorizon M Q α = M := by
  rw [kiselevRadInnerHorizon_def, hΔ, sub_self, Real.sqrt_zero, sub_zero]

/-- Characterization of horizon merger `r₊ = r₋ ↔ M^2 = Q^2 - α` when `0 ≤ M^2 - (Q^2 - α)`. -/
theorem kiselevRadOuterHorizon_eq_innerHorizon_iff {M Q α : ℝ}
    (hΔ : 0 ≤ M ^ 2 - (Q ^ 2 - α)) :
    kiselevRadOuterHorizon M Q α = kiselevRadInnerHorizon M Q α ↔ M ^ 2 = Q ^ 2 - α := by
  rw [kiselevRadOuterHorizon_def, kiselevRadInnerHorizon_def]
  constructor
  · intro heq
    have hs0 : Real.sqrt (M ^ 2 - (Q ^ 2 - α)) = 0 := by linarith
    have hsub0 : M ^ 2 - (Q ^ 2 - α) = 0 := (Real.sqrt_eq_zero hΔ).mp hs0
    exact sub_eq_zero.mp hsub0
  · intro heq
    rw [heq, sub_self, Real.sqrt_zero, add_zero, sub_zero]

/-- Positivity `0 < r₋` of the inner radiation horizon when `0 < M`, `α < Q^2`, and
`Q^2 - α ≤ M^2`. -/
theorem kiselevRadInnerHorizon_pos {M Q α : ℝ} (hM : 0 < M) (hα : α < Q ^ 2)
    (hΔ : Q ^ 2 - α ≤ M ^ 2) :
    0 < kiselevRadInnerHorizon M Q α := by
  rw [kiselevRadInnerHorizon_def]
  have hlt : M ^ 2 - (Q ^ 2 - α) < M ^ 2 := sub_lt_self (M ^ 2) (sub_pos.mpr hα)
  have hsqrt : Real.sqrt (M ^ 2 - (Q ^ 2 - α)) < M := by
    calc Real.sqrt (M ^ 2 - (Q ^ 2 - α))
        < Real.sqrt (M ^ 2) := Real.sqrt_lt_sqrt (sub_nonneg.mpr hΔ) hlt
      _ = M := Real.sqrt_sq hM.le
  linarith

/-- Positivity `0 < r₊` of the outer radiation horizon when `0 < M`. -/
theorem kiselevRadOuterHorizon_pos {M Q α : ℝ} (hM : 0 < M) :
    0 < kiselevRadOuterHorizon M Q α := by
  rw [kiselevRadOuterHorizon_def]
  linarith [Real.sqrt_nonneg (M ^ 2 - (Q ^ 2 - α))]

/-- Vieta sum identity `r₊ + r₋ = 2 * M` for the radiation horizons. -/
@[simp, grind =]
theorem kiselevRadOuterHorizon_add_innerHorizon (M Q α : ℝ) :
    kiselevRadOuterHorizon M Q α + kiselevRadInnerHorizon M Q α = 2 * M := by
  rw [kiselevRadOuterHorizon_def, kiselevRadInnerHorizon_def]
  ring

/-- Vieta product identity `r₊ * r₋ = Q^2 - α` for the radiation horizons when
`0 ≤ M^2 - (Q^2 - α)`. -/
@[simp, grind =]
theorem kiselevRadOuterHorizon_mul_innerHorizon {M Q α : ℝ}
    (hΔ : 0 ≤ M ^ 2 - (Q ^ 2 - α)) :
    kiselevRadOuterHorizon M Q α * kiselevRadInnerHorizon M Q α = Q ^ 2 - α := by
  rw [kiselevRadOuterHorizon_def, kiselevRadInnerHorizon_def]
  have hsq : Real.sqrt (M ^ 2 - (Q ^ 2 - α)) ^ 2 = M ^ 2 - (Q ^ 2 - α) :=
    Real.sq_sqrt hΔ
  nlinarith

/-- Harmonic barrier ratio `(r₊ * r₋) / (r₊ + r₋) = (Q^2 - α) / (2 * M)` for `M ≠ 0` and
`0 ≤ M^2 - (Q^2 - α)`. -/
theorem kiselevRadHorizon_harmonic_ratio {M Q α : ℝ} (hM : M ≠ 0)
    (hΔ : 0 ≤ M ^ 2 - (Q ^ 2 - α)) :
    (kiselevRadOuterHorizon M Q α * kiselevRadInnerHorizon M Q α) /
      (kiselevRadOuterHorizon M Q α + kiselevRadInnerHorizon M Q α) =
      (Q ^ 2 - α) / (2 * M) := by
  have h2M : 2 * M ≠ 0 := mul_ne_zero two_ne_zero hM
  have hsum : kiselevRadOuterHorizon M Q α + kiselevRadInnerHorizon M Q α ≠ 0 := by
    rw [kiselevRadOuterHorizon_add_innerHorizon]
    exact h2M
  rw [div_eq_div_iff hsum h2M, kiselevRadOuterHorizon_mul_innerHorizon hΔ,
    kiselevRadOuterHorizon_add_innerHorizon]

/-- Closed-form expression `r₊ - r₋ = 2 * √(M^2 - (Q^2 - α))` for the horizon gap. -/
theorem kiselevRadOuterHorizon_sub_innerHorizon (M Q α : ℝ) :
    kiselevRadOuterHorizon M Q α - kiselevRadInnerHorizon M Q α =
      2 * Real.sqrt (M ^ 2 - (Q ^ 2 - α)) := by
  rw [kiselevRadOuterHorizon_def, kiselevRadInnerHorizon_def]
  ring

/-- Strict monotonicity of the horizon gap `r₊ - r₋` with respect to the quintessence
parameter `α`. -/
theorem kiselevRadHorizon_gap_strictMono_alpha {M Q α₁ α₂ : ℝ}
    (hΔ : 0 ≤ M ^ 2 - (Q ^ 2 - α₁)) (hα : α₁ < α₂) :
    kiselevRadOuterHorizon M Q α₁ - kiselevRadInnerHorizon M Q α₁ <
      kiselevRadOuterHorizon M Q α₂ - kiselevRadInnerHorizon M Q α₂ := by
  rw [kiselevRadOuterHorizon_sub_innerHorizon, kiselevRadOuterHorizon_sub_innerHorizon]
  have hlt : M ^ 2 - (Q ^ 2 - α₁) < M ^ 2 - (Q ^ 2 - α₂) := by linarith
  have hsqrt : Real.sqrt (M ^ 2 - (Q ^ 2 - α₁)) < Real.sqrt (M ^ 2 - (Q ^ 2 - α₂)) :=
    Real.sqrt_lt_sqrt hΔ hlt
  linarith

/-- Exact positive-horizon existence characterization for `kiselevRadLapse M Q α` when `0 < M`:
`(∃ r > 0, kiselevRadLapse M Q α r = 0) ↔ Q^2 - α ≤ M^2`. -/
theorem exists_pos_kiselevRadLapse_eq_zero_iff {M Q α : ℝ} (hM : 0 < M) :
    (∃ r > 0, kiselevRadLapse M Q α r = 0) ↔ Q ^ 2 - α ≤ M ^ 2 := by
  constructor
  · rintro ⟨r, hr, h0⟩
    by_contra hlt
    have hneg : M ^ 2 - (Q ^ 2 - α) < 0 := by linarith
    exact (kiselevRadLapse_pos_of_discriminant_neg hr.ne' hneg).ne' h0
  · intro hΔ
    have hr : 0 < kiselevRadOuterHorizon M Q α := kiselevRadOuterHorizon_pos hM
    exact ⟨kiselevRadOuterHorizon M Q α, hr,
      (kiselevRadLapse_eq_zero_iff hr.ne' (sub_nonneg.mpr hΔ)).mpr (Or.inl rfl)⟩

/-- Counterexample `(M, Q, α) = (1, 0, 1 / 2)` showing a positive outer horizon root of
`kiselevRadLapse` exists even when `¬ (|Q| ≥ α)`, with `0 < M` and `0 < α`. -/
theorem erratum_horizon_reality_counterexample_abs :
    0 < kiselevRadOuterHorizon 1 0 (1 / 2) ∧
      kiselevRadLapse 1 0 (1 / 2) (kiselevRadOuterHorizon 1 0 (1 / 2)) = 0 ∧
      ¬ (|(0 : ℝ)| ≥ 1 / 2) := by
  have hr : 0 < kiselevRadOuterHorizon 1 0 (1 / 2) := kiselevRadOuterHorizon_pos (by norm_num)
  exact ⟨hr, (kiselevRadLapse_eq_zero_iff hr.ne' (by norm_num)).mpr (Or.inl rfl), by norm_num⟩

/-- Positively charged counterexample `(M, Q, α) = (1, 1 / 4, 1 / 2)` showing a positive outer
horizon root of `kiselevRadLapse` exists even when `¬ (|Q| ≥ α)`, with `0 < M`, `0 < Q`, and
`0 < α`. -/
theorem erratum_horizon_reality_counterexample_abs_pos_charge :
    0 < kiselevRadOuterHorizon 1 (1 / 4) (1 / 2) ∧
      kiselevRadLapse 1 (1 / 4) (1 / 2) (kiselevRadOuterHorizon 1 (1 / 4) (1 / 2)) = 0 ∧
      ¬ (|(1 / 4 : ℝ)| ≥ 1 / 2) := by
  have hr : 0 < kiselevRadOuterHorizon 1 (1 / 4) (1 / 2) :=
    kiselevRadOuterHorizon_pos (by norm_num)
  exact ⟨hr, (kiselevRadLapse_eq_zero_iff hr.ne' (by norm_num)).mpr (Or.inl rfl), by norm_num⟩

/-- Counterexample `(M, Q, α) = (2, 2, 1 / 2)` showing a positive outer horizon root of
`kiselevRadLapse` exists even when `¬ (M ≥ Q^2 - α)`, with `0 < M`, `0 < Q`, and `0 < α`. -/
theorem erratum_horizon_reality_counterexample_mass :
    0 < kiselevRadOuterHorizon 2 2 (1 / 2) ∧
      kiselevRadLapse 2 2 (1 / 2) (kiselevRadOuterHorizon 2 2 (1 / 2)) = 0 ∧
      ¬ ((2 : ℝ) ≥ (2 : ℝ) ^ 2 - 1 / 2) := by
  have hr : 0 < kiselevRadOuterHorizon 2 2 (1 / 2) := kiselevRadOuterHorizon_pos (by norm_num)
  exact ⟨hr, (kiselevRadLapse_eq_zero_iff hr.ne' (by norm_num)).mpr (Or.inl rfl), by norm_num⟩

/-- Counterexample `(M, Q, α) = (3 / 5, 4 / 5, 1 / 20)` showing that `M ≥ Q^2 - α` and
`|Q| ≥ α` can both hold for `0 < M`, `0 < Q`, `0 < α` while `0 < kiselevRadLapse M Q α r` for
every `r ≠ 0` (no horizon exists). -/
theorem erratum_horizon_reality_counterexample_converse :
    (3 / 5 : ℝ) ≥ (4 / 5 : ℝ) ^ 2 - 1 / 20 ∧ |(4 / 5 : ℝ)| ≥ 1 / 20 ∧
      ∀ r : ℝ, r ≠ 0 → 0 < kiselevRadLapse (3 / 5) (4 / 5) (1 / 20) r := by
  refine ⟨by norm_num, by norm_num, fun r hr ↦ ?_⟩
  exact kiselevRadLapse_pos_of_discriminant_neg hr (by norm_num)

/-- Negation of necessity of `M ≥ Q^2 - α ∧ |Q| ≥ α` for the existence of a positive horizon root
of `kiselevRadLapse M Q α` when `0 < M` and `0 < α`. -/
theorem erratum_horizon_reality_not_necessary :
    ¬ (∀ M Q α : ℝ, 0 < M → 0 < α →
      (∃ r > 0, kiselevRadLapse M Q α r = 0) → M ≥ Q ^ 2 - α ∧ |Q| ≥ α) := by
  intro h
  obtain ⟨hr, h0, hnot⟩ := erratum_horizon_reality_counterexample_abs
  exact hnot (h 1 0 (1 / 2) (by norm_num) (by norm_num) ⟨_, hr, h0⟩).2

/-- Negation of necessity of `M ≥ Q^2 - α ∧ |Q| ≥ α` for the existence of a positive horizon root
of `kiselevRadLapse M Q α` even on the strictly positively charged regime `0 < M`, `0 < Q`,
`0 < α`. -/
theorem erratum_horizon_reality_not_necessary_pos_charge :
    ¬ (∀ M Q α : ℝ, 0 < M → 0 < Q → 0 < α →
      (∃ r > 0, kiselevRadLapse M Q α r = 0) → M ≥ Q ^ 2 - α ∧ |Q| ≥ α) := by
  intro h
  obtain ⟨hr, h0, hnot⟩ := erratum_horizon_reality_counterexample_abs_pos_charge
  exact hnot (h 1 (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num) ⟨_, hr, h0⟩).2

/-- Negation of sufficiency of `M ≥ Q^2 - α` and `|Q| ≥ α` for the existence of a nonzero horizon
root of `kiselevRadLapse M Q α` when `0 < M`, `0 < Q`, and `0 < α`. -/
theorem erratum_horizon_reality_not_sufficient :
    ¬ (∀ M Q α : ℝ, 0 < M → 0 < Q → 0 < α →
      M ≥ Q ^ 2 - α → |Q| ≥ α → ∃ r ≠ 0, kiselevRadLapse M Q α r = 0) := by
  intro h
  obtain ⟨h1, h2, hpos⟩ := erratum_horizon_reality_counterexample_converse
  obtain ⟨r, hr, h0⟩ := h (3 / 5) (4 / 5) (1 / 20) (by norm_num) (by norm_num) (by norm_num) h1 h2
  exact (hpos r hr).ne' h0

/-! ### 4. Extremum Radius `r₀`, Global Extrema, `λ`-Domain, and Benchmarks -/

/-- Extremum radius `r₀ = (Q^2 - α) / M` at which `f_rad(r)` attains its global minimum and
`v_mod(r)` attains its global peak on `(0, ∞)`. -/
noncomputable def kiselevRadMinRadius (M Q α : ℝ) : ℝ :=
  (Q ^ 2 - α) / M

/-- Definitional unfolding of `kiselevRadMinRadius`. -/
theorem kiselevRadMinRadius_def (M Q α : ℝ) :
    kiselevRadMinRadius M Q α = (Q ^ 2 - α) / M := rfl

/-- Positivity `0 < r₀` of the extremum radius when `0 < M` and `α < Q^2`. -/
theorem kiselevRadMinRadius_pos {M Q α : ℝ} (hM : 0 < M) (hα : α < Q ^ 2) :
    0 < kiselevRadMinRadius M Q α :=
  div_pos (sub_pos.mpr hα) hM

/-- Exact square-completion identity for `kiselevRadLapse` when `r ≠ 0` and `Q^2 ≠ α`. -/
theorem kiselevRadLapse_eq_sub_sq {M Q α r : ℝ} (hr : r ≠ 0) (hQα : Q ^ 2 ≠ α) :
    kiselevRadLapse M Q α r =
      (1 - M ^ 2 / (Q ^ 2 - α)) + (Q ^ 2 - α) * (1 / r - M / (Q ^ 2 - α)) ^ 2 := by
  rw [kiselevRadLapse_def]
  have hsub : Q ^ 2 - α ≠ 0 := sub_ne_zero.mpr hQα
  field_simp
  ring

/-- Evaluation of `kiselevRadLapse` at the extremum radius `r₀ = (Q^2 - α) / M`. -/
theorem kiselevRadLapse_minRadius {M Q α : ℝ} (hM : M ≠ 0) (hQα : Q ^ 2 ≠ α) :
    kiselevRadLapse M Q α (kiselevRadMinRadius M Q α) = 1 - M ^ 2 / (Q ^ 2 - α) := by
  have hsub : Q ^ 2 - α ≠ 0 := sub_ne_zero.mpr hQα
  have hr₀ : kiselevRadMinRadius M Q α ≠ 0 := by
    rw [kiselevRadMinRadius_def]
    exact div_ne_zero hsub hM
  rw [kiselevRadLapse_eq_sub_sq hr₀ hQα, kiselevRadMinRadius_def]
  have hzero : 1 / ((Q ^ 2 - α) / M) - M / (Q ^ 2 - α) = 0 := by
    field_simp
    ring
  rw [hzero]
  ring

/-- Global minimality of `kiselevRadLapse` on `(0, ∞)` at `r₀ = (Q^2 - α) / M` when `0 < M`
and `α < Q^2`. -/
theorem kiselevRadLapse_minRadius_le {M Q α r : ℝ} (hM : 0 < M) (hα : α < Q ^ 2)
    (hr : 0 < r) :
    kiselevRadLapse M Q α (kiselevRadMinRadius M Q α) ≤ kiselevRadLapse M Q α r := by
  have hQα : Q ^ 2 ≠ α := ne_of_gt hα
  rw [kiselevRadLapse_minRadius hM.ne' hQα, kiselevRadLapse_eq_sub_sq hr.ne' hQα]
  have hnonneg : 0 ≤ (Q ^ 2 - α) * (1 / r - M / (Q ^ 2 - α)) ^ 2 :=
    mul_nonneg (sub_pos.mpr hα).le (sq_nonneg _)
  linarith

/-- Strict global minimality of `kiselevRadLapse` on `(0, ∞)` at `r₀ = (Q^2 - α) / M` when
`0 < M` and `α < Q^2`. -/
theorem kiselevRadLapse_minRadius_lt {M Q α r : ℝ} (hM : 0 < M) (hα : α < Q ^ 2)
    (hr : 0 < r) (hne : r ≠ kiselevRadMinRadius M Q α) :
    kiselevRadLapse M Q α (kiselevRadMinRadius M Q α) < kiselevRadLapse M Q α r := by
  have hQα : Q ^ 2 ≠ α := ne_of_gt hα
  have hsub : 0 < Q ^ 2 - α := sub_pos.mpr hα
  rw [kiselevRadLapse_minRadius hM.ne' hQα, kiselevRadLapse_eq_sub_sq hr.ne' hQα]
  have hdiff_ne : 1 / r - M / (Q ^ 2 - α) ≠ 0 := by
    intro hzero
    apply hne
    rw [kiselevRadMinRadius_def]
    have heq : 1 / r = M / (Q ^ 2 - α) := sub_eq_zero.mp hzero
    have hmul : M * r = Q ^ 2 - α := by
      field_simp [hr.ne', hsub.ne'] at heq
      linarith
    field_simp [hM.ne']
    linarith
  have hpos : 0 < (Q ^ 2 - α) * (1 / r - M / (Q ^ 2 - α)) ^ 2 :=
    mul_pos hsub (sq_pos_of_ne_zero hdiff_ne)
  linarith

/-- Order-theoretic `IsMinOn` formulation of the global minimum of `kiselevRadLapse` on
`Set.Ioi 0`. -/
theorem isMinOn_kiselevRadLapse_Ioi {M Q α : ℝ} (hM : 0 < M) (hα : α < Q ^ 2) :
    IsMinOn (kiselevRadLapse M Q α) (Set.Ioi 0) (kiselevRadMinRadius M Q α) :=
  fun _ hr ↦ kiselevRadLapse_minRadius_le hM hα hr

/-- Order-theoretic `IsLeast` formulation for the image of `kiselevRadLapse` on `Set.Ioi 0`. -/
theorem isLeast_kiselevRadLapse_image_Ioi {M Q α : ℝ} (hM : 0 < M) (hα : α < Q ^ 2) :
    IsLeast (kiselevRadLapse M Q α '' Set.Ioi 0) (1 - M ^ 2 / (Q ^ 2 - α)) := by
  refine ⟨⟨kiselevRadMinRadius M Q α, kiselevRadMinRadius_pos hM hα,
    kiselevRadLapse_minRadius hM.ne' (ne_of_gt hα)⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  rw [← kiselevRadLapse_minRadius hM.ne' (ne_of_gt hα)]
  exact kiselevRadLapse_minRadius_le hM hα hr

/-- In the sub-extremal regime `0 < Q^2 - α < M^2`, the extremum radius `r₀` lies strictly
between the inner and outer horizons: `r₋ < r₀ < r₊`. -/
theorem kiselevRadInnerHorizon_lt_minRadius_lt_outerHorizon {M Q α : ℝ}
    (hpos : 0 < Q ^ 2 - α) (hlt : Q ^ 2 - α < M ^ 2) :
    kiselevRadInnerHorizon M Q α < kiselevRadMinRadius M Q α ∧
      kiselevRadMinRadius M Q α < kiselevRadOuterHorizon M Q α := by
  have hM2 : 0 < M ^ 2 := lt_trans hpos hlt
  have hM : M ≠ 0 := by
    intro hzero
    rw [hzero] at hM2
    norm_num at hM2
  set s : ℝ := Real.sqrt (M ^ 2 - (Q ^ 2 - α))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
  have hs_sq : s ^ 2 = M ^ 2 - (Q ^ 2 - α) := Real.sq_sqrt (sub_pos.mpr hlt).le
  have hQα_eq : Q ^ 2 - α = M ^ 2 - s ^ 2 := by linarith
  have hs_lt_abs : s < |M| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sub_pos.mpr hlt).le (sub_lt_self (M ^ 2) hpos)
  rw [kiselevRadInnerHorizon_def, kiselevRadMinRadius_def, kiselevRadOuterHorizon_def]
  change M - s < (Q ^ 2 - α) / M ∧ (Q ^ 2 - α) / M < M + s
  rw [hQα_eq]
  have hdiff1 : (M ^ 2 - s ^ 2) / M - (M - s) = s * (M - s) / M := by
    field_simp
    ring
  have hdiff2 : M + s - (M ^ 2 - s ^ 2) / M = s * (M + s) / M := by
    field_simp
    ring
  rcases lt_or_gt_of_ne hM with hMneg | hMpos
  · have habs : |M| = -M := abs_of_neg hMneg
    have h1 : M - s < 0 := by linarith
    have h2 : M + s < 0 := by linarith
    have hp1 : 0 < s * (M - s) / M := div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hs_pos h1) hMneg
    have hp2 : 0 < s * (M + s) / M := div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hs_pos h2) hMneg
    constructor <;> linarith
  · have habs : |M| = M := abs_of_pos hMpos
    have h1 : 0 < M - s := by linarith
    have h2 : 0 < M + s := by linarith
    have hp1 : 0 < s * (M - s) / M := div_pos (mul_pos hs_pos h1) hMpos
    have hp2 : 0 < s * (M + s) / M := div_pos (mul_pos hs_pos h2) hMpos
    constructor <;> linarith

/-- Evaluation of `kiselevRadModShiftSq` at `r₀ = (Q^2 - α) / M`. -/
theorem kiselevRadModShiftSq_minRadius {M Q α : ℝ} (hQα : Q ^ 2 ≠ α) (lam : ℝ) :
    kiselevRadModShiftSq M Q α lam (kiselevRadMinRadius M Q α) =
      (1 + lam) * (M ^ 2 / (Q ^ 2 - α) + lam) := by
  rw [kiselevRadModShiftSq_def, kiselevRadMinRadius_def]
  have hsub : Q ^ 2 - α ≠ 0 := sub_ne_zero.mpr hQα
  field_simp [hsub]
  ring

/-- Peak modified Painlevé–Gullstrand shift velocity at `r₀` in terms of `(M, Q, α, lam)`. -/
theorem kiselevRadModShift_peak {M Q α : ℝ} (hQα : Q ^ 2 ≠ α) (lam : ℝ) :
    kiselevRadModShift M Q α lam (kiselevRadMinRadius M Q α) =
      Real.sqrt ((1 + lam) * (M ^ 2 / (Q ^ 2 - α) + lam)) := by
  rw [kiselevRadModShift_def, kiselevRadModShiftSq_minRadius hQα lam]

/-- Peak modified Painlevé–Gullstrand shift velocity at `r₀` written with `M / r₀`. -/
theorem kiselevRadModShift_peak_minRadius {M Q α : ℝ} (hQα : Q ^ 2 ≠ α) (lam : ℝ) :
    kiselevRadModShift M Q α lam (kiselevRadMinRadius M Q α) =
      Real.sqrt ((1 + lam) * (M / kiselevRadMinRadius M Q α + lam)) := by
  rw [kiselevRadModShift_peak hQα lam, kiselevRadMinRadius_def]
  have hsub : Q ^ 2 - α ≠ 0 := sub_ne_zero.mpr hQα
  have hdiv : M / ((Q ^ 2 - α) / M) = M ^ 2 / (Q ^ 2 - α) := by
    field_simp [hsub]
  rw [hdiv]

/-- Global maximality of the modified Painlevé–Gullstrand shift velocity `v_mod(r)` on `(0, ∞)`
at `r₀ = (Q^2 - α) / M` when `-1 < lam`, `0 < M`, and `α < Q^2`. -/
theorem kiselevRadModShift_le_peak {M Q α lam r : ℝ} (hlam : -1 < lam) (hM : 0 < M)
    (hα : α < Q ^ 2) (hr : 0 < r) :
    kiselevRadModShift M Q α lam r ≤ kiselevRadModShift M Q α lam (kiselevRadMinRadius M Q α) := by
  rw [kiselevRadModShift_def, kiselevRadModShift_def,
    kiselevRadModShiftSq_eq_mul_sub_lapse, kiselevRadModShiftSq_eq_mul_sub_lapse]
  apply Real.sqrt_le_sqrt
  have h1lam : 0 < 1 + lam := by linarith
  have hlapse :
      kiselevRadLapse M Q α (kiselevRadMinRadius M Q α) ≤ kiselevRadLapse M Q α r :=
    kiselevRadLapse_minRadius_le hM hα hr
  exact mul_le_mul_of_nonneg_left (by linarith) h1lam.le

/-- Order-theoretic `IsMaxOn` formulation of the global peak of `kiselevRadModShift` on
`Set.Ioi 0`. -/
theorem isMaxOn_kiselevRadModShift_Ioi {M Q α lam : ℝ} (hlam : -1 < lam) (hM : 0 < M)
    (hα : α < Q ^ 2) :
    IsMaxOn (kiselevRadModShift M Q α lam) (Set.Ioi 0) (kiselevRadMinRadius M Q α) :=
  fun _ hr ↦ kiselevRadModShift_le_peak hlam hM hα hr

/-- Strict global maximality of `v_mod(r)` on `(0, ∞)` at `r₀` on the physical branch
`-1 < lam` and `-M^2 / (Q^2 - α) < lam`. -/
theorem kiselevRadModShift_lt_peak {M Q α lam r : ℝ} (hlam : -1 < lam) (hM : 0 < M)
    (hα : α < Q ^ 2) (hphys : -M ^ 2 / (Q ^ 2 - α) < lam) (hr : 0 < r)
    (hne : r ≠ kiselevRadMinRadius M Q α) :
    kiselevRadModShift M Q α lam r < kiselevRadModShift M Q α lam (kiselevRadMinRadius M Q α) := by
  have h1lam : 0 < 1 + lam := by linarith
  have hQα : Q ^ 2 ≠ α := ne_of_gt hα
  have hrad_pos : 0 < kiselevRadModShiftSq M Q α lam (kiselevRadMinRadius M Q α) := by
    rw [kiselevRadModShiftSq_minRadius hQα lam]
    have hsec : 0 < M ^ 2 / (Q ^ 2 - α) + lam := by
      have hneg_eq : -M ^ 2 / (Q ^ 2 - α) = -(M ^ 2 / (Q ^ 2 - α)) := by ring
      linarith
    exact mul_pos h1lam hsec
  rw [kiselevRadModShift_def, kiselevRadModShift_def]
  rcases lt_or_ge (kiselevRadModShiftSq M Q α lam r) 0 with hr_neg | hr_nonneg
  · rw [Real.sqrt_eq_zero_of_nonpos hr_neg.le]
    exact Real.sqrt_pos.mpr hrad_pos
  · apply Real.sqrt_lt_sqrt hr_nonneg
    rw [kiselevRadModShiftSq_eq_mul_sub_lapse, kiselevRadModShiftSq_eq_mul_sub_lapse]
    have hlapse :
        kiselevRadLapse M Q α (kiselevRadMinRadius M Q α) < kiselevRadLapse M Q α r :=
      kiselevRadLapse_minRadius_lt hM hα hr hne
    exact mul_lt_mul_of_pos_left (by linarith) h1lam

/-- Exact strict positivity equivalence for the peak radicand `(1 + lam) * (M / r₀ + lam)`
defining the domain `(A ∩ B) ∪ (C ∩ D)`. -/
private theorem kiselevRadModShiftSq_peak_pos_iff (M r₀ lam : ℝ) :
    0 < (1 + lam) * (M / r₀ + lam) ↔
      (lam > -1 ∧ lam > -M / r₀) ∨ (lam < -1 ∧ lam < -M / r₀) := by
  rw [mul_pos_iff]
  have hneg : -M / r₀ = -(M / r₀) := by ring
  rw [hneg]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- Exact nonnegativity equivalence for the peak radicand `(1 + lam) * (M / r₀ + lam)`. -/
private theorem kiselevRadModShiftSq_peak_nonneg_iff (M r₀ lam : ℝ) :
    0 ≤ (1 + lam) * (M / r₀ + lam) ↔
      (lam ≥ -1 ∧ lam ≥ -M / r₀) ∨ (lam ≤ -1 ∧ lam ≤ -M / r₀) := by
  rw [mul_nonneg_iff]
  have hneg : -M / r₀ = -(M / r₀) := by ring
  rw [hneg]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- Physical lapse branch `A = {λ | λ > -1}` of the radiation modified Painlevé–Gullstrand
parameter domain. -/
def kiselevRadLambdaPosSet : Set ℝ := {lam : ℝ | lam > -1}

theorem kiselevRadLambdaPosSet_def : kiselevRadLambdaPosSet = {lam : ℝ | lam > -1} := rfl

@[simp, grind =]
theorem mem_kiselevRadLambdaPosSet_iff (lam : ℝ) :
    lam ∈ kiselevRadLambdaPosSet ↔ lam > -1 := Iff.rfl

/-- Upper radicand branch `B = {λ | λ > -M / r₀}` of the radiation parameter domain. -/
noncomputable def kiselevRadLambdaUpperBranch (M Q α : ℝ) : Set ℝ :=
  {lam : ℝ | lam > -M / kiselevRadMinRadius M Q α}

theorem kiselevRadLambdaUpperBranch_def (M Q α : ℝ) :
    kiselevRadLambdaUpperBranch M Q α = {lam : ℝ | lam > -M / kiselevRadMinRadius M Q α} := rfl

@[simp, grind =]
theorem mem_kiselevRadLambdaUpperBranch_iff (M Q α lam : ℝ) :
    lam ∈ kiselevRadLambdaUpperBranch M Q α ↔ lam > -M / kiselevRadMinRadius M Q α := Iff.rfl

/-- Lower lapse branch `C = {λ | λ < -1}` of the radiation parameter domain. -/
def kiselevRadLambdaNegSet : Set ℝ := {lam : ℝ | lam < -1}

theorem kiselevRadLambdaNegSet_def : kiselevRadLambdaNegSet = {lam : ℝ | lam < -1} := rfl

@[simp, grind =]
theorem mem_kiselevRadLambdaNegSet_iff (lam : ℝ) :
    lam ∈ kiselevRadLambdaNegSet ↔ lam < -1 := Iff.rfl

/-- Lower radicand branch `D = {λ | λ < -M / r₀}` of the radiation parameter domain. -/
noncomputable def kiselevRadLambdaLowerBranch (M Q α : ℝ) : Set ℝ :=
  {lam : ℝ | lam < -M / kiselevRadMinRadius M Q α}

theorem kiselevRadLambdaLowerBranch_def (M Q α : ℝ) :
    kiselevRadLambdaLowerBranch M Q α = {lam : ℝ | lam < -M / kiselevRadMinRadius M Q α} := rfl

@[simp, grind =]
theorem mem_kiselevRadLambdaLowerBranch_iff (M Q α lam : ℝ) :
    lam ∈ kiselevRadLambdaLowerBranch M Q α ↔ lam < -M / kiselevRadMinRadius M Q α := Iff.rfl

/-- Admissible parameter domain `(A ∩ B) ∪ (C ∩ D)` where the radiation peak radicand
`(1 + λ)(M / r₀ + λ)` is strictly positive. -/
noncomputable def kiselevRadLambdaDomain (M Q α : ℝ) : Set ℝ :=
  (kiselevRadLambdaPosSet ∩ kiselevRadLambdaUpperBranch M Q α) ∪
    (kiselevRadLambdaNegSet ∩ kiselevRadLambdaLowerBranch M Q α)

theorem kiselevRadLambdaDomain_def (M Q α : ℝ) :
    kiselevRadLambdaDomain M Q α =
      (kiselevRadLambdaPosSet ∩ kiselevRadLambdaUpperBranch M Q α) ∪
        (kiselevRadLambdaNegSet ∩ kiselevRadLambdaLowerBranch M Q α) := rfl

/-- Membership in `(A ∩ B) ∪ (C ∩ D)` characterizes strict positivity of the radiation peak
radicand `(1 + λ)(M / r₀ + λ)`. -/
@[simp, grind =]
theorem mem_kiselevRadLambdaDomain_iff (M Q α lam : ℝ) :
    lam ∈ kiselevRadLambdaDomain M Q α ↔
      0 < (1 + lam) * (M / kiselevRadMinRadius M Q α + lam) := by
  rw [kiselevRadLambdaDomain_def, Set.mem_union, Set.mem_inter_iff, Set.mem_inter_iff,
    mem_kiselevRadLambdaPosSet_iff, mem_kiselevRadLambdaUpperBranch_iff,
    mem_kiselevRadLambdaNegSet_iff, mem_kiselevRadLambdaLowerBranch_iff,
    ← kiselevRadModShiftSq_peak_pos_iff]

/-- Exact strict positivity equivalence for `kiselevRadModShiftSq` at `r₀ = (Q^2 - α) / M`. -/
theorem kiselevRadModShiftSq_minRadius_pos_iff {M Q α : ℝ} (hQα : Q ^ 2 ≠ α) (lam : ℝ) :
    0 < kiselevRadModShiftSq M Q α lam (kiselevRadMinRadius M Q α) ↔
      (lam > -1 ∧ lam > -M / kiselevRadMinRadius M Q α) ∨
        (lam < -1 ∧ lam < -M / kiselevRadMinRadius M Q α) := by
  rw [kiselevRadModShiftSq_minRadius hQα lam]
  have hsub : Q ^ 2 - α ≠ 0 := sub_ne_zero.mpr hQα
  have hdiv : M ^ 2 / (Q ^ 2 - α) = M / kiselevRadMinRadius M Q α := by
    rw [kiselevRadMinRadius_def]
    field_simp [hsub]
  rw [hdiv]
  exact kiselevRadModShiftSq_peak_pos_iff M (kiselevRadMinRadius M Q α) lam

/-- Characterization of strict positivity of `kiselevRadModShiftSq` at `r₀` via membership in
`kiselevRadLambdaDomain M Q α` (`(A ∩ B) ∪ (C ∩ D)`). -/
theorem kiselevRadModShiftSq_minRadius_pos_iff_mem_lambdaDomain {M Q α : ℝ} (hQα : Q ^ 2 ≠ α)
    (lam : ℝ) :
    0 < kiselevRadModShiftSq M Q α lam (kiselevRadMinRadius M Q α) ↔
      lam ∈ kiselevRadLambdaDomain M Q α := by
  rw [kiselevRadModShiftSq_minRadius_pos_iff hQα lam, mem_kiselevRadLambdaDomain_iff,
    kiselevRadModShiftSq_peak_pos_iff]

/-- Exact nonnegativity equivalence for `kiselevRadModShiftSq` at `r₀ = (Q^2 - α) / M`. -/
theorem kiselevRadModShiftSq_minRadius_nonneg_iff {M Q α : ℝ} (hQα : Q ^ 2 ≠ α) (lam : ℝ) :
    0 ≤ kiselevRadModShiftSq M Q α lam (kiselevRadMinRadius M Q α) ↔
      (lam ≥ -1 ∧ lam ≥ -M / kiselevRadMinRadius M Q α) ∨
        (lam ≤ -1 ∧ lam ≤ -M / kiselevRadMinRadius M Q α) := by
  rw [kiselevRadModShiftSq_minRadius hQα lam]
  have hsub : Q ^ 2 - α ≠ 0 := sub_ne_zero.mpr hQα
  have hdiv : M ^ 2 / (Q ^ 2 - α) = M / kiselevRadMinRadius M Q α := by
    rw [kiselevRadMinRadius_def]
    field_simp [hsub]
  rw [hdiv]
  exact kiselevRadModShiftSq_peak_nonneg_iff M (kiselevRadMinRadius M Q α) lam

/-- Strict monotonicity of the modified Painlevé–Gullstrand shift velocity `v_mod(r; lam)` with
respect to `lam` on the physical branch (`-1 < lam₁` and
`0 ≤ kiselevRadShiftSq M Q α r + lam₁`). -/
theorem kiselevRadModShift_strictMono_lambda {M Q α lam₁ lam₂ r : ℝ} (hlam₁ : -1 < lam₁)
    (hphys : 0 ≤ kiselevRadShiftSq M Q α r + lam₁) (hlt : lam₁ < lam₂) :
    kiselevRadModShift M Q α lam₁ r < kiselevRadModShift M Q α lam₂ r := by
  rw [kiselevRadModShift_def, kiselevRadModShift_def,
    kiselevRadModShiftSq_eq_mul_shiftSq_add, kiselevRadModShiftSq_eq_mul_shiftSq_add]
  have ha1 : 0 < 1 + lam₁ := by linarith
  have ha2 : 1 + lam₁ < 1 + lam₂ := by linarith
  have hb2 : kiselevRadShiftSq M Q α r + lam₁ < kiselevRadShiftSq M Q α r + lam₂ := by linarith
  have hsq1 : 0 ≤ (1 + lam₁) * (kiselevRadShiftSq M Q α r + lam₁) :=
    mul_nonneg ha1.le hphys
  have hsq_lt :
      (1 + lam₁) * (kiselevRadShiftSq M Q α r + lam₁) <
        (1 + lam₂) * (kiselevRadShiftSq M Q α r + lam₂) :=
    mul_lt_mul'' ha2 hb2 ha1.le hphys
  exact Real.sqrt_lt_sqrt hsq1 hsq_lt

/-- Strict monotonicity of the peak shift velocity `v_mod(r₀; lam)` with respect to `lam` on the
physical branch `A ∩ B` (`-1 < lam₁` and `-M / r₀ ≤ lam₁`). -/
theorem kiselevRadModShift_peak_strictMono_lambda {M Q α lam₁ lam₂ : ℝ} (hM : 0 < M)
    (hα : α < Q ^ 2) (hlam₁ : -1 < lam₁) (hB : -M / kiselevRadMinRadius M Q α ≤ lam₁)
    (hlt : lam₁ < lam₂) :
    kiselevRadModShift M Q α lam₁ (kiselevRadMinRadius M Q α) <
      kiselevRadModShift M Q α lam₂ (kiselevRadMinRadius M Q α) := by
  apply kiselevRadModShift_strictMono_lambda hlam₁ _ hlt
  rw [kiselevRadShiftSq_def, kiselevRadMinRadius_def]
  have hsub : Q ^ 2 - α ≠ 0 := (sub_pos.mpr hα).ne'
  have h1 :
      2 * M / ((Q ^ 2 - α) / M) - (Q ^ 2 - α) / ((Q ^ 2 - α) / M) ^ 2 =
        M / ((Q ^ 2 - α) / M) := by
    field_simp [hM.ne', hsub]
    ring
  rw [h1]
  have h2 : -M / ((Q ^ 2 - α) / M) = -(M / ((Q ^ 2 - α) / M)) := by ring
  rw [kiselevRadMinRadius_def, h2] at hB
  linarith

/-! #### Benchmark Evaluations (`M = 1`, `Q = 3 / 4`, `α ∈ {0, 1 / 2}`) -/

/-- Sub-extremal benchmark extremum radius `r₀ = 9 / 16` (`0.5625`) at `M = 1`, `Q = 3 / 4`,
`α = 0`. -/
theorem kiselevRadMinRadius_benchmark_zero :
    kiselevRadMinRadius 1 (3 / 4) 0 = 9 / 16 := by
  rw [kiselevRadMinRadius_def]
  norm_num

/-- Sub-extremal benchmark extremum radius `r₀ = 1 / 16` (`0.0625`) at `M = 1`, `Q = 3 / 4`,
`α = 1 / 2`. -/
theorem kiselevRadMinRadius_benchmark_half :
    kiselevRadMinRadius 1 (3 / 4) (1 / 2) = 1 / 16 := by
  rw [kiselevRadMinRadius_def]
  norm_num

/-- Sub-extremal benchmark minimum lapse `f_rad(9 / 16) = -7 / 9` at `M = 1`, `Q = 3 / 4`,
`α = 0`. -/
theorem kiselevRadLapse_benchmark_zero :
    kiselevRadLapse 1 (3 / 4) 0 (9 / 16) = -7 / 9 := by
  rw [kiselevRadLapse_def]
  norm_num

/-- Sub-extremal benchmark minimum lapse `f_rad(1 / 16) = -15` at `M = 1`, `Q = 3 / 4`,
`α = 1 / 2`. -/
theorem kiselevRadLapse_benchmark_half :
    kiselevRadLapse 1 (3 / 4) (1 / 2) (1 / 16) = -15 := by
  rw [kiselevRadLapse_def]
  norm_num

/-- Sub-extremal benchmark horizon identities and ordering at `M = 1`, `Q = 3 / 4`, `α = 0`. -/
theorem kiselevRadHorizon_benchmark_zero :
    kiselevRadOuterHorizon 1 (3 / 4) 0 + kiselevRadInnerHorizon 1 (3 / 4) 0 = 2 ∧
      kiselevRadOuterHorizon 1 (3 / 4) 0 * kiselevRadInnerHorizon 1 (3 / 4) 0 = 9 / 16 ∧
      kiselevRadInnerHorizon 1 (3 / 4) 0 < 9 / 16 ∧
      (9 / 16 : ℝ) < kiselevRadOuterHorizon 1 (3 / 4) 0 := by
  have hΔ : 0 ≤ (1 : ℝ) ^ 2 - ((3 / 4 : ℝ) ^ 2 - 0) := by norm_num
  have hpos : 0 < (3 / 4 : ℝ) ^ 2 - 0 := by norm_num
  have hlt : (3 / 4 : ℝ) ^ 2 - 0 < (1 : ℝ) ^ 2 := by norm_num
  obtain ⟨h1, h2⟩ := kiselevRadInnerHorizon_lt_minRadius_lt_outerHorizon hpos hlt
  rw [kiselevRadMinRadius_benchmark_zero] at h1 h2
  refine ⟨?_, ?_, h1, h2⟩
  · rw [kiselevRadOuterHorizon_add_innerHorizon]
    norm_num
  · rw [kiselevRadOuterHorizon_mul_innerHorizon hΔ]
    norm_num

/-- Sub-extremal benchmark horizon identities and ordering at `M = 1`, `Q = 3 / 4`,
`α = 1 / 2`. -/
theorem kiselevRadHorizon_benchmark_half :
    kiselevRadOuterHorizon 1 (3 / 4) (1 / 2) +
        kiselevRadInnerHorizon 1 (3 / 4) (1 / 2) = 2 ∧
      kiselevRadOuterHorizon 1 (3 / 4) (1 / 2) *
        kiselevRadInnerHorizon 1 (3 / 4) (1 / 2) = 1 / 16 ∧
      kiselevRadInnerHorizon 1 (3 / 4) (1 / 2) < 1 / 16 ∧
      (1 / 16 : ℝ) < kiselevRadOuterHorizon 1 (3 / 4) (1 / 2) := by
  have hΔ : 0 ≤ (1 : ℝ) ^ 2 - ((3 / 4 : ℝ) ^ 2 - 1 / 2) := by norm_num
  have hpos : 0 < (3 / 4 : ℝ) ^ 2 - 1 / 2 := by norm_num
  have hlt : (3 / 4 : ℝ) ^ 2 - 1 / 2 < (1 : ℝ) ^ 2 := by norm_num
  obtain ⟨h1, h2⟩ := kiselevRadInnerHorizon_lt_minRadius_lt_outerHorizon hpos hlt
  rw [kiselevRadMinRadius_benchmark_half] at h1 h2
  refine ⟨?_, ?_, h1, h2⟩
  · rw [kiselevRadOuterHorizon_add_innerHorizon]
    norm_num
  · rw [kiselevRadOuterHorizon_mul_innerHorizon hΔ]
    norm_num

/-- Sub-extremal benchmark peak modified shift velocity at `M = 1`, `Q = 3 / 4`, `α = 0`,
including the `lam ∈ {10, 50}` evaluations. -/
theorem kiselevRadModShift_peak_benchmark_zero (lam : ℝ) :
    kiselevRadModShift 1 (3 / 4) 0 lam (9 / 16) = Real.sqrt ((1 + lam) * (16 / 9 + lam)) ∧
      kiselevRadModShift 1 (3 / 4) 0 10 (9 / 16) = Real.sqrt (1166 / 9) ∧
      kiselevRadModShift 1 (3 / 4) 0 50 (9 / 16) = Real.sqrt (7922 / 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [kiselevRadModShift_def, kiselevRadModShiftSq_def]
    ring_nf
  · rw [kiselevRadModShift_def, kiselevRadModShiftSq_def]
    norm_num
  · rw [kiselevRadModShift_def, kiselevRadModShiftSq_def]
    norm_num

/-- Sub-extremal benchmark peak modified shift velocity at `M = 1`, `Q = 3 / 4`, `α = 1 / 2`,
including the `lam ∈ {10, 50}` evaluations. -/
theorem kiselevRadModShift_peak_benchmark_half (lam : ℝ) :
    kiselevRadModShift 1 (3 / 4) (1 / 2) lam (1 / 16) = Real.sqrt ((1 + lam) * (16 + lam)) ∧
      kiselevRadModShift 1 (3 / 4) (1 / 2) 10 (1 / 16) = Real.sqrt 286 ∧
      kiselevRadModShift 1 (3 / 4) (1 / 2) 50 (1 / 16) = Real.sqrt 3366 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [kiselevRadModShift_def, kiselevRadModShiftSq_def]
    ring_nf
  · rw [kiselevRadModShift_def, kiselevRadModShiftSq_def]
    norm_num
  · rw [kiselevRadModShift_def, kiselevRadModShiftSq_def]
    norm_num

end Papers.arxiv_2510_07263

end
