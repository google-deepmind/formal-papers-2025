module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damião J. Araújo, Aelson Sobral, Eduardo V.
   Teixeira, José Miguel Urbano, "Borderline regularity in singular free boundary problems",
   arXiv:2508.14736, https://arxiv.org/abs/2508.14736, DOI:
   https://doi.org/10.1080/03605302.2026.2704981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
public import Papers.arxiv_2508_14736.EnergySetup
public import Papers.arxiv_2508_14736.AffineTranslation

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import Papers.arxiv_2508_14736.LogLipschitzBridge
import Papers.arxiv_2508_14736.LogLipschitzPointwise

/-!
# Interior Log-Lipschitz Regularity for Bounded Potentials

This module formalizes Proposition 3.2 (`\label{log lipschitz regularity}`, lines 417–459) in
Section 3 of *Borderline regularity in singular free boundary problems* (`arXiv:2508.14736v1`,
`ASTU4-FINAL.tex`), under standard Lean axioms.

Combining the everywhere pointwise dyadic affine approximation of `LogLipschitzPointwise` with the
abstract dyadic-to-Log-Lipschitz bridge of `LogLipschitzBridge`, we prove interior continuity of
`TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)` on `B_1(0)`, sharp interior
`L^∞` and Log-Lipschitz estimates on concentric balls with normalization `‖u‖_{L²(B_1)} + √M`, and
non-vacuity and boundary-separation witnesses on `W^{1,2}(B_1(0))`.

## Main declarations (in `namespace Papers.«arxiv-2508.14736»`)

* `Papers.«arxiv-2508.14736».exists_logLipschitz_closedBall_of_isLocalEnergyMinimizer`,
  `Papers.«arxiv-2508.14736».exists_logLipschitz_closedBall_autonomous`:
  parametric interior `L^∞` and Log-Lipschitz bounds on `closedBall 0 R` (`0 < R < 1`).
* `Papers.«arxiv-2508.14736».continuousOn_preciseRepresentative_ball_one`:
  interior continuity of `preciseRepresentative` on `B_1(0)`.
* `Papers.«arxiv-2508.14736».exists_logLipschitz_closedBall_half_two_div`,
  `Papers.«arxiv-2508.14736».exists_logLipschitz_closedBall_half_one_add`,
  `Papers.«arxiv-2508.14736».exists_logLipschitz_closedBall_half_of_dist_le_half`,
  `Papers.«arxiv-2508.14736».exists_logLipschitz_ball_half_of_dist_le_half`,
  `Papers.«arxiv-2508.14736».exists_logLipschitz_ball_quarter` (and `_autonomous` variants):
  interior Log-Lipschitz regularity on `closedBall 0 (1 / 2)`, `ball 0 (1 / 2)`, and
  `ball 0 (1 / 4)`.
* `Papers.«arxiv-2508.14736».isLocalEnergyMinimizer_affineW1p_zero`,
  `Papers.«arxiv-2508.14736».eqOn_preciseRepresentative_affineW1p`,
  `Papers.«arxiv-2508.14736».exists_nonconstant_affineW1p_logLipschitz_witness`,
  `Papers.«arxiv-2508.14736».not_forall_logLipschitz_ball_half_literal_w1p`:
  non-vacuity and boundary-separation witnesses on `W^{1,2}(B_1(0))`.

## Source correspondence

Corresponds to Section 3, Proposition 3.2 (`\label{log lipschitz regularity}`, `lines 417–459`) of
`ASTU4-FINAL.tex` (`arXiv:2508.14736v1`).

## Formalization notes

* In `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`, Proposition 3.2, line 420), two standard scaling
  refinements are needed:
  1. When `σ ≢ 0` with `|σ(x, t)| ≤ M`, rescaling into the smallness regime `|σ_*(x, t)| ≤ δ₀`
     requires amplitude `b_s ≳ ‖u‖_{L²(B_1)} + √M`, so the multiplicative factor is
     `‖u‖_{L²(B_1)} + √M` (reducing to `‖u‖_{L²(B_1)}` when `M = 0`).
  2. On all of `B_{1/2}`, `|x - y| ln(|x - y|⁻¹) → 0` as `|x - y| → 1⁻`, which fails for
     nonconstant affine harmonic minimizers (`not_forall_logLipschitz_ball_half_literal_w1p`); the
     literal `ln(|x - y|⁻¹)` form holds for `‖x - y‖ ≤ 1 / 2` (and unconditionally on `B_{1/4}`),
     while on all of `closedBall 0 (1 / 2)` it holds with `ln(2 / ‖x - y‖)` or
     `1 + ln(‖x - y‖⁻¹)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

/-! ### Interior Log-Lipschitz regularity and continuity on `B_1(0)` -/

section LogLipschitzRegularity

variable {n : ℕ}

private theorem le_mul_of_forall_pos_add {A C N D : ℝ} (hC : 0 < C) (hD : 0 ≤ D)
    (h : ∀ ε > 0, A ≤ C * (N + ε) * D) :
    A ≤ C * N * D := by
  rcases eq_or_lt_of_le hD with rfl | hD_pos
  · simpa using h 1 one_pos
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hCD : 0 < C * D := mul_pos hC hD_pos
    have h1 := h (δ / (C * D)) (div_pos hδ hCD)
    have hid : C * (N + δ / (C * D)) * D = C * N * D + δ := by
      calc C * (N + δ / (C * D)) * D = C * N * D + (C * D) * (δ / (C * D)) := by ring
        _ = C * N * D + δ := by rw [mul_div_cancel₀ δ hCD.ne']
    rwa [hid] at h1

private theorem dist_le_log_div_of_dyadic_approx
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {S : Set E} {r R₀ K₀ K₂ B D A : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hR₀ : 0 < R₀) (hK₀ : 0 < K₀) (hK₂ : 0 < K₂) (hB : 0 < B)
    (hDA : 2 * D ≤ A) (hA1 : 1 ≤ A) (hdiam : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ D)
    (happrox : ∀ x ∈ S, ∃ (a : ℕ → ℝ) (b : ℕ → E),
      a 0 = 0 ∧ b 0 = 0 ∧ (∀ k : ℕ, ‖b (k + 1) - b k‖ ≤ K₂ * B) ∧
      ∀ k : ℕ, ∀ z ∈ Metric.ball x (R₀ * r ^ k), |u z - (a k + ⟪b k, z - x⟫_ℝ)| ≤ K₀ * B * r ^ k) :
    let R₁ := min R₀ (1 / 2)
    let C := max (2 * K₀ / (R₁ * Real.log 2))
      ((2 * K₀ / (r * R₁) + K₂ * max 0 (Real.log R₁) / Real.log r⁻¹) / Real.log 2 +
        K₂ / Real.log r⁻¹)
    (∀ x ∈ S, |u x| ≤ K₀ * B) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → |u x - u y| ≤ C * B * ‖x - y‖ * Real.log (A / ‖x - y‖)) := by
  intro R₁ C
  have hR₁_pos : 0 < R₁ := lt_min hR₀ (by norm_num)
  have hR₁_le : R₁ ≤ R₀ := min_le_left _ _
  have hR₁_half : R₁ ≤ 1 / 2 := min_le_right _ _
  have hpt : ∀ x ∈ S, |u x| ≤ K₀ * B := fun x hx ↦ by
    obtain ⟨a, b, ha0, hb0, _, hap⟩ := happrox x hx
    simpa [ha0, hb0, sub_self, inner_zero_left, add_zero, pow_zero, mul_one] using
      hap 0 x (Metric.mem_ball_self (by simpa using hR₀))
  refine ⟨hpt, fun x hx y hy hxy_ne ↦ ?_⟩
  have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 hxy_ne
  have hxy_D : ‖x - y‖ ≤ D := hdiam x hx y hy
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ Real.log (A / ‖x - y‖) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ hxy_pos).2 (by linarith))
  have hln_nn : 0 ≤ Real.log (A / ‖x - y‖) := hlog2_pos.le.trans hlog2_le
  rcases lt_or_ge ‖x - y‖ R₁ with hlt | hge
  · have hnear := logLipschitz_of_dyadic_affine_approx_of_dist_lt hr0 hr1 hR₁_pos
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (mul_pos hK₀ hB).le (mul_pos hK₂ hB).le le_rfl
      (fun w hw ↦ by
        obtain ⟨a, b, _, hb0, hbs, hap⟩ := happrox w hw
        refine ⟨a, b, by simp [hb0], hbs, fun k z hz ↦ hap k z ?_⟩
        exact Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hR₁_le (pow_nonneg hr0.le k)) hz)
      hx hxy_ne hlt (hlt.le.trans hR₁_half)
    rw [show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num] at hnear
    have hlog_mono : Real.log (‖x - y‖⁻¹) ≤ Real.log (A / ‖x - y‖) := by
      refine Real.log_le_log (inv_pos.2 hxy_pos) ?_
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right hA1 hxy_pos.le
    have hfac_eq :
        ((2 * (K₀ * B) / (r * R₁) + 0 + K₂ * B * max 0 (Real.log R₁) / Real.log r⁻¹) / Real.log 2 +
            K₂ * B / Real.log r⁻¹) =
          (((2 * K₀ / (r * R₁) + K₂ * max 0 (Real.log R₁) / Real.log r⁻¹) / Real.log 2 +
            K₂ / Real.log r⁻¹) * B) := by ring
    rw [hfac_eq] at hnear
    have hle_C : ((2 * K₀ / (r * R₁) + K₂ * max 0 (Real.log R₁) / Real.log r⁻¹) / Real.log 2 +
        K₂ / Real.log r⁻¹) ≤ C := le_max_right _ _
    have hC_pos : 0 ≤ ((2 * K₀ / (r * R₁) + K₂ * max 0 (Real.log R₁) / Real.log r⁻¹) /
        Real.log 2 + K₂ / Real.log r⁻¹) := by
      have : 0 < Real.log r⁻¹ := Real.log_pos ((one_lt_inv₀ hr0).2 hr1)
      positivity
    have hln_inv_nn : 0 ≤ Real.log (‖x - y‖⁻¹) :=
      Real.log_nonneg ((one_le_inv₀ hxy_pos).2 (hlt.le.trans (hR₁_half.trans (by norm_num))))
    have hC_nn : 0 ≤ C := hC_pos.trans hle_C
    calc |u x - u y|
        ≤ (((2 * K₀ / (r * R₁) + K₂ * max 0 (Real.log R₁) / Real.log r⁻¹) / Real.log 2 +
              K₂ / Real.log r⁻¹) * B) * ‖x - y‖ * Real.log (‖x - y‖⁻¹) := hnear
      _ ≤ (C * B) * ‖x - y‖ * Real.log (A / ‖x - y‖) := by
          gcongr
      _ = C * B * ‖x - y‖ * Real.log (A / ‖x - y‖) := by ring
  · have hdiff : |u x - u y| ≤ 2 * K₀ * B := by
      calc |u x - u y| ≤ |u x| + |u y| := abs_sub _ _
        _ ≤ K₀ * B + K₀ * B := add_le_add (hpt x hx) (hpt y hy)
        _ = 2 * K₀ * B := by ring
    have hprod : R₁ * Real.log 2 ≤ ‖x - y‖ * Real.log (A / ‖x - y‖) :=
      mul_le_mul hge hlog2_le hlog2_pos.le hxy_pos.le
    have hle_C : 2 * K₀ / (R₁ * Real.log 2) ≤ C := le_max_left _ _
    have hC_nn : 0 ≤ C :=
      (div_pos (by positivity) (mul_pos hR₁_pos hlog2_pos)).le.trans hle_C
    calc |u x - u y| ≤ 2 * K₀ * B := hdiff
      _ = (2 * K₀ / (R₁ * Real.log 2)) * B * (R₁ * Real.log 2) := by
          field_simp [hR₁_pos.ne', hlog2_pos.ne']
      _ ≤ C * B * (‖x - y‖ * Real.log (A / ‖x - y‖)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hle_C hB.le) hprod
            (mul_nonneg hR₁_pos.le hlog2_pos.le) (mul_nonneg hC_nn hB.le)
      _ = C * B * ‖x - y‖ * Real.log (A / ‖x - y‖) := by ring

/-- **Parametric interior `L^∞` and Log-Lipschitz estimate on `closedBall 0 R` (`0 < R < 1`).**
For any `0 < R < 1`, there exists `C > 0` depending only on `n` and `R` such that the precise
representative `uRep` of any local energy minimizer `u ∈ W^{1,2}(B_1(0))` with `|σ(x, t)| ≤ M`
satisfies `|uRep x| ≤ C * N` and `|uRep x - uRep y| ≤ C * N * ‖x - y‖ * Real.log (4 / ‖x - y‖)`
for all `x ≠ y` in `closedBall 0 R`, where `N = ‖u‖_{L²(B_1)} + √M`. -/
theorem exists_logLipschitz_closedBall_of_isLocalEnergyMinimizer (n : ℕ) {R : ℝ} (hR0 : 0 < R)
    (hR1 : R < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℝ} {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        0 ≤ M → Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ M) →
        IsLocalEnergyMinimizer σ u →
        let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
        let N :=
          √(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2) + √M
        (∀ x ∈ Metric.closedBall 0 R, |uRep x| ≤ C * N) ∧
        (∀ x ∈ Metric.closedBall 0 R, ∀ y ∈ Metric.closedBall 0 R, x ≠ y →
          |uRep x - uRep y| ≤ C * N * ‖x - y‖ * Real.log (4 / ‖x - y‖)) := by
  obtain ⟨r₀, K₀, _, K_b, hr₀_pos, hr₀_le, hK₀, _, hKb, hdyad⟩ :=
    exists_dyadic_affine_approx_preciseRepresentative n hR0 hR1
  have hr₀_lt1 : r₀ < 1 := hr₀_le.trans_lt (by norm_num)
  let R₀ : ℝ := (1 - R) / 2
  have hR₀ : 0 < R₀ := div_pos (sub_pos.2 hR1) zero_lt_two
  let R₁ : ℝ := min R₀ (1 / 2)
  have hR₁ : 0 < R₁ := lt_min hR₀ (by norm_num)
  let C_lip : ℝ := max (2 * K₀ / (R₁ * Real.log 2))
    ((2 * K₀ / (r₀ * R₁) + K_b * max 0 (Real.log R₁) / Real.log r₀⁻¹) / Real.log 2 +
      K_b / Real.log r₀⁻¹)
  have hClip_pos : 0 < C_lip := lt_max_of_lt_left (div_pos (by positivity)
    (mul_pos hR₁ (Real.log_pos one_lt_two)))
  let C : ℝ := max K₀ C_lip
  have hC_pos : 0 < C := lt_max_of_lt_left hK₀
  refine ⟨C, hC_pos, ?_⟩
  intro M σ u hM hσ_meas hσ_bdd hu uRep N
  have hN_nn : 0 ≤ N := by dsimp [N]; positivity
  have hdiam : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
      ∀ y ∈ Metric.closedBall 0 R, ‖x - y‖ ≤ 2 := fun x hx y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    linarith [norm_sub_le x y]
  have heps : ∀ ε > 0,
      (∀ x ∈ Metric.closedBall 0 R, |uRep x| ≤ C * (N + ε) * 1) ∧
      (∀ x ∈ Metric.closedBall 0 R, ∀ y ∈ Metric.closedBall 0 R, x ≠ y →
        |uRep x - uRep y| ≤ C * (N + ε) * (‖x - y‖ * Real.log (4 / ‖x - y‖))) := by
    intro ε hε
    have hB : 0 < N + ε := by linarith
    have hstep := dist_le_log_div_of_dyadic_approx hr₀_pos hr₀_lt1 hR₀ hK₀ hKb hB
      (by norm_num : (2 : ℝ) * 2 ≤ 4) (by norm_num : (1 : ℝ) ≤ 4) hdiam
      (fun x₀ hx₀ ↦ by
        obtain ⟨a, b, ha0, hb0, _, hbs, hap⟩ :=
          hdyad hM hB (by dsimp [N]; linarith) hσ_meas hσ_bdd hu x₀ hx₀
        exact ⟨a, b, ha0, hb0, hbs, hap⟩)
    refine ⟨fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_⟩
    · calc |uRep x| ≤ K₀ * (N + ε) := hstep.1 x hx
        _ ≤ C * (N + ε) * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hB.le
    · have hln_nn : 0 ≤ ‖x - y‖ * Real.log (4 / ‖x - y‖) :=
        mul_nonneg (norm_nonneg _) ((Real.log_pos one_lt_two).le.trans
          (Real.log_le_log zero_lt_two ((le_div_iff₀ (norm_sub_pos_iff.2 hne)).2
            (by linarith [hdiam x hx y hy]))))
      calc |uRep x - uRep y| ≤ C_lip * (N + ε) * ‖x - y‖ * Real.log (4 / ‖x - y‖) :=
            hstep.2 x hx y hy hne
        _ = C_lip * (N + ε) * (‖x - y‖ * Real.log (4 / ‖x - y‖)) := by ring
        _ ≤ C * (N + ε) * (‖x - y‖ * Real.log (4 / ‖x - y‖)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hB.le) hln_nn
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_⟩
  · simpa using le_mul_of_forall_pos_add hC_pos zero_le_one (fun ε hε ↦ (heps ε hε).1 x hx)
  · have hln_nn : 0 ≤ ‖x - y‖ * Real.log (4 / ‖x - y‖) :=
      mul_nonneg (norm_nonneg _) ((Real.log_pos one_lt_two).le.trans
        (Real.log_le_log zero_lt_two ((le_div_iff₀ (norm_sub_pos_iff.2 hne)).2
          (by linarith [hdiam x hx y hy]))))
    have h1 := le_mul_of_forall_pos_add hC_pos hln_nn (fun ε hε ↦ (heps ε hε).2 x hx y hy hne)
    linarith

/-- Autonomous-potential specialization of
`exists_logLipschitz_closedBall_of_isLocalEnergyMinimizer`. -/
theorem exists_logLipschitz_closedBall_autonomous (n : ℕ) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℝ} {σ : ℝ → ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        0 ≤ M → Measurable σ → (∀ t, |σ t| ≤ M) →
        IsLocalEnergyMinimizer (fun _ ↦ σ) u →
        let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
        let N :=
          √(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2) + √M
        (∀ x ∈ Metric.closedBall 0 R, |uRep x| ≤ C * N) ∧
        (∀ x ∈ Metric.closedBall 0 R, ∀ y ∈ Metric.closedBall 0 R, x ≠ y →
          |uRep x - uRep y| ≤ C * N * ‖x - y‖ * Real.log (4 / ‖x - y‖)) := by
  obtain ⟨C, hC, h⟩ := exists_logLipschitz_closedBall_of_isLocalEnergyMinimizer n hR0 hR1
  exact ⟨C, hC, fun {M σ u} hM hσ hbdd hu ↦
    h (σ := fun _ ↦ σ) hM (hσ.comp measurable_snd) (fun _ ↦ hbdd) hu⟩

private def logModulus (t : ℝ) : ℝ :=
  Real.log 4 * |t| - |t| * Real.log |t|

private theorem continuous_logModulus : Continuous logModulus :=
  (continuous_const.mul continuous_abs).sub (Real.Continuous.mul_log continuous_abs)

private theorem logModulus_zero : logModulus 0 = 0 := by
  simp [logModulus]

private theorem mul_log_four_div_eq_logModulus {t : ℝ} (ht : 0 < t) :
    t * Real.log (4 / t) = logModulus t := by
  rw [logModulus, abs_of_pos ht, Real.log_div (by norm_num) ht.ne']
  ring

private theorem dist_preciseRepresentative_le_logModulus
    {C N R : ℝ} {uRep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hbound : ∀ x ∈ Metric.closedBall 0 R, ∀ y ∈ Metric.closedBall 0 R, x ≠ y →
      |uRep x - uRep y| ≤ C * N * ‖x - y‖ * Real.log (4 / ‖x - y‖))
    {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ Metric.closedBall 0 R) (hy : y ∈ Metric.closedBall 0 R) :
    dist (uRep x) (uRep y) ≤ C * N * logModulus (dist x y) := by
  by_cases hxy : x = y
  · simp [hxy, logModulus_zero]
  · rw [Real.dist_eq, dist_eq_norm, ← mul_log_four_div_eq_logModulus (norm_sub_pos_iff.2 hxy),
      ← mul_assoc]
    exact hbound x hx y hy hxy

/-- **Interior continuity of the precise representative on `B_1(0)`.**
For any local energy minimizer `u ∈ W^{1,2}(B_1(0))` of a bounded jointly measurable potential,
`TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)` is continuous on `ball 0 1`. -/
theorem continuousOn_preciseRepresentative_ball_one
    {M : ℝ} {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2}
    (hM : 0 ≤ M) (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    (hu : IsLocalEnergyMinimizer σ u) :
    ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u))
      (Metric.ball 0 1) := by
  let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
  intro x hx
  have hx_lt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  let R : ℝ := (‖x‖ + 1) / 2
  have hR0 : 0 < R := by dsimp [R]; positivity
  have hR1 : R < 1 := by dsimp [R]; linarith
  obtain ⟨C, _, hR⟩ := exists_logLipschitz_closedBall_of_isLocalEnergyMinimizer n hR0 hR1
  have hmod := (hR hM hσ_meas hσ_bdd hu).2
  let N := √(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2) + √M
  have hcont_R : ContinuousOn uRep (Metric.closedBall 0 R) := by
    rw [Metric.continuousOn_iff]
    intro z hz ε hε
    have hc : Continuous (fun t ↦ C * N * logModulus t) :=
      continuous_const.mul continuous_logModulus
    have hlim : Tendsto (fun t ↦ C * N * logModulus t) (𝓝 0) (𝓝 0) := by
      simpa [logModulus_zero, mul_zero] using hc.tendsto 0
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.1 hlim ε hε
    refine ⟨δ, hδ_pos, fun y hy hyz ↦ ?_⟩
    have h1 := dist_preciseRepresentative_le_logModulus hmod hy hz
    have h2 : |C * N * logModulus (dist y z)| < ε := by
      simpa [Real.dist_eq] using hδ (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hyz)
    exact h1.trans_lt ((le_abs_self _).trans_lt h2)
  have hx_ballR : x ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
  exact (hcont_R.continuousAt
    (Metric.closedBall_mem_nhds_of_mem hx_ballR)).continuousWithinAt

/-- **Global `L^∞` and `ln(2 / ‖x - y‖)` Log-Lipschitz bound on `closedBall 0 (1 / 2)`.** -/
theorem exists_logLipschitz_closedBall_half_two_div (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℝ} {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        0 ≤ M → Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ M) →
        IsLocalEnergyMinimizer σ u →
        let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
        let N :=
          √(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2) + √M
        (∀ x ∈ Metric.closedBall 0 (1 / 2), |uRep x| ≤ C * N) ∧
        (∀ x ∈ Metric.closedBall 0 (1 / 2), ∀ y ∈ Metric.closedBall 0 (1 / 2), x ≠ y →
          |uRep x - uRep y| ≤ C * N * ‖x - y‖ * Real.log (2 / ‖x - y‖)) := by
  obtain ⟨r₀, K₀, _, K_b, hr₀_pos, hr₀_le, hK₀, _, hKb, hdyad⟩ :=
    exists_dyadic_affine_approx_preciseRepresentative n (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
  have hr₀_lt1 : r₀ < 1 := hr₀_le.trans_lt (by norm_num)
  let R₀ : ℝ := (1 - (1 / 2 : ℝ)) / 2
  have hR₀ : 0 < R₀ := by dsimp [R₀]; norm_num
  let R₁ : ℝ := min R₀ (1 / 2)
  have hR₁ : 0 < R₁ := lt_min hR₀ (by norm_num)
  let C_lip : ℝ := max (2 * K₀ / (R₁ * Real.log 2))
    ((2 * K₀ / (r₀ * R₁) + K_b * max 0 (Real.log R₁) / Real.log r₀⁻¹) / Real.log 2 +
      K_b / Real.log r₀⁻¹)
  have hClip_pos : 0 < C_lip := lt_max_of_lt_left (div_pos (by positivity)
    (mul_pos hR₁ (Real.log_pos one_lt_two)))
  let C : ℝ := max K₀ C_lip
  have hC_pos : 0 < C := lt_max_of_lt_left hK₀
  refine ⟨C, hC_pos, ?_⟩
  intro M σ u hM hσ_meas hσ_bdd hu uRep N
  have hN_nn : 0 ≤ N := by dsimp [N]; positivity
  have hdiam : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2),
      ∀ y ∈ Metric.closedBall 0 (1 / 2), ‖x - y‖ ≤ 1 := fun x hx y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    linarith [norm_sub_le x y]
  have heps : ∀ ε > 0,
      (∀ x ∈ Metric.closedBall 0 (1 / 2), |uRep x| ≤ C * (N + ε) * 1) ∧
      (∀ x ∈ Metric.closedBall 0 (1 / 2), ∀ y ∈ Metric.closedBall 0 (1 / 2), x ≠ y →
        |uRep x - uRep y| ≤ C * (N + ε) * (‖x - y‖ * Real.log (2 / ‖x - y‖))) := by
    intro ε hε
    have hB : 0 < N + ε := by linarith
    have hstep := dist_le_log_div_of_dyadic_approx hr₀_pos hr₀_lt1 hR₀ hK₀ hKb hB
      (by norm_num : (2 : ℝ) * 1 ≤ 2) (by norm_num : (1 : ℝ) ≤ 2) hdiam
      (fun x₀ hx₀ ↦ by
        obtain ⟨a, b, ha0, hb0, _, hbs, hap⟩ :=
          hdyad hM hB (by dsimp [N]; linarith) hσ_meas hσ_bdd hu x₀ hx₀
        exact ⟨a, b, ha0, hb0, hbs, hap⟩)
    refine ⟨fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_⟩
    · calc |uRep x| ≤ K₀ * (N + ε) := hstep.1 x hx
        _ ≤ C * (N + ε) * 1 := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hB.le
    · have hln_nn : 0 ≤ ‖x - y‖ * Real.log (2 / ‖x - y‖) :=
        mul_nonneg (norm_nonneg _) ((Real.log_pos one_lt_two).le.trans
          (Real.log_le_log zero_lt_two ((le_div_iff₀ (norm_sub_pos_iff.2 hne)).2
            (by linarith [hdiam x hx y hy]))))
      calc |uRep x - uRep y| ≤ C_lip * (N + ε) * ‖x - y‖ * Real.log (2 / ‖x - y‖) :=
            hstep.2 x hx y hy hne
        _ = C_lip * (N + ε) * (‖x - y‖ * Real.log (2 / ‖x - y‖)) := by ring
        _ ≤ C * (N + ε) * (‖x - y‖ * Real.log (2 / ‖x - y‖)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) hB.le) hln_nn
  refine ⟨fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_⟩
  · simpa using le_mul_of_forall_pos_add hC_pos zero_le_one (fun ε hε ↦ (heps ε hε).1 x hx)
  · have hln_nn : 0 ≤ ‖x - y‖ * Real.log (2 / ‖x - y‖) :=
      mul_nonneg (norm_nonneg _) ((Real.log_pos one_lt_two).le.trans
        (Real.log_le_log zero_lt_two ((le_div_iff₀ (norm_sub_pos_iff.2 hne)).2
          (by linarith [hdiam x hx y hy]))))
    have h1 := le_mul_of_forall_pos_add hC_pos hln_nn (fun ε hε ↦ (heps ε hε).2 x hx y hy hne)
    linarith

/-- Autonomous-potential specialization of `exists_logLipschitz_closedBall_half_two_div`. -/
theorem exists_logLipschitz_closedBall_half_two_div_autonomous (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℝ} {σ : ℝ → ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        0 ≤ M → Measurable σ → (∀ t, |σ t| ≤ M) →
        IsLocalEnergyMinimizer (fun _ ↦ σ) u →
        let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
        let N :=
          √(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2) + √M
        (∀ x ∈ Metric.closedBall 0 (1 / 2), |uRep x| ≤ C * N) ∧
        (∀ x ∈ Metric.closedBall 0 (1 / 2), ∀ y ∈ Metric.closedBall 0 (1 / 2), x ≠ y →
          |uRep x - uRep y| ≤ C * N * ‖x - y‖ * Real.log (2 / ‖x - y‖)) := by
  obtain ⟨C, hC, h⟩ := exists_logLipschitz_closedBall_half_two_div n
  exact ⟨C, hC, fun {M σ u} hM hσ hbdd hu ↦
    h (σ := fun _ ↦ σ) hM (hσ.comp measurable_snd) (fun _ ↦ hbdd) hu⟩

/-- **Global `L^∞` and `1 + ln(‖x - y‖⁻¹)` Log-Lipschitz bound on `closedBall 0 (1 / 2)`.** -/
theorem exists_logLipschitz_closedBall_half_one_add (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℝ} {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        0 ≤ M → Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ M) →
        IsLocalEnergyMinimizer σ u →
        let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
        let N :=
          √(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2) + √M
        (∀ x ∈ Metric.closedBall 0 (1 / 2), |uRep x| ≤ C * N) ∧
        (∀ x ∈ Metric.closedBall 0 (1 / 2), ∀ y ∈ Metric.closedBall 0 (1 / 2), x ≠ y →
          |uRep x - uRep y| ≤ C * N * ‖x - y‖ * (1 + Real.log (‖x - y‖⁻¹))) := by
  obtain ⟨C, hC, h⟩ := exists_logLipschitz_closedBall_half_two_div n
  refine ⟨C, hC, fun {M σ u} hM hσ_meas hσ_bdd hu ↦ ?_⟩
  obtain ⟨hbdd, hlip⟩ := h hM hσ_meas hσ_bdd hu
  refine ⟨hbdd, fun x hx y hy hne ↦ ?_⟩
  have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 hne
  have hlog2_le1 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos zero_lt_two).trans_eq (by norm_num)
  have hlog_eq : Real.log (2 / ‖x - y‖) = Real.log 2 + Real.log (‖x - y‖⁻¹) := by
    rw [div_eq_mul_inv, Real.log_mul two_ne_zero (inv_ne_zero hxy_pos.ne')]
  have hN_nn : 0 ≤ √(∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      W1p.value u z ^ 2) + √M := by positivity
  calc |TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) x -
          TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) y|
      ≤ C * (√(∫ z in Metric.ball 0 1, W1p.value u z ^ 2) + √M) * ‖x - y‖ *
          (Real.log 2 + Real.log (‖x - y‖⁻¹)) := by rw [← hlog_eq]; exact hlip x hx y hy hne
    _ ≤ C * (√(∫ z in Metric.ball 0 1, W1p.value u z ^ 2) + √M) * ‖x - y‖ *
          (1 + Real.log (‖x - y‖⁻¹)) := by gcongr

/-- Autonomous-potential specialization of `exists_logLipschitz_closedBall_half_one_add`. -/
theorem exists_logLipschitz_closedBall_half_one_add_autonomous (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℝ} {σ : ℝ → ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        0 ≤ M → Measurable σ → (∀ t, |σ t| ≤ M) →
        IsLocalEnergyMinimizer (fun _ ↦ σ) u →
        let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
        let N :=
          √(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2) + √M
        (∀ x ∈ Metric.closedBall 0 (1 / 2), |uRep x| ≤ C * N) ∧
        (∀ x ∈ Metric.closedBall 0 (1 / 2), ∀ y ∈ Metric.closedBall 0 (1 / 2), x ≠ y →
          |uRep x - uRep y| ≤ C * N * ‖x - y‖ * (1 + Real.log (‖x - y‖⁻¹))) := by
  obtain ⟨C, hC, h⟩ := exists_logLipschitz_closedBall_half_one_add n
  exact ⟨C, hC, fun {M σ u} hM hσ hbdd hu ↦
    h (σ := fun _ ↦ σ) hM (hσ.comp measurable_snd) (fun _ ↦ hbdd) hu⟩

/-- **Literal `ln(‖x - y‖⁻¹)` Log-Lipschitz bound on `closedBall 0 (1 / 2)` for `‖x - y‖ ≤ 1 / 2`.**
-/
theorem exists_logLipschitz_closedBall_half_of_dist_le_half (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℝ} {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        0 ≤ M → Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ M) →
        IsLocalEnergyMinimizer σ u →
        let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
        let N :=
          √(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2) + √M
        ∀ x ∈ Metric.closedBall 0 (1 / 2), ∀ y ∈ Metric.closedBall 0 (1 / 2),
          x ≠ y → ‖x - y‖ ≤ 1 / 2 →
          |uRep x - uRep y| ≤ C * N * ‖x - y‖ * Real.log (‖x - y‖⁻¹) := by
  obtain ⟨C₀, hC₀, h⟩ := exists_logLipschitz_closedBall_half_two_div n
  refine ⟨2 * C₀, by positivity, fun {M σ u} hM hσ_meas hσ_bdd hu x hx y hy hne hxy_le ↦ ?_⟩
  have hxy_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.2 hne
  have h2_le : 2 ≤ ‖x - y‖⁻¹ := by
    rw [le_inv_comm₀ zero_lt_two hxy_pos]; linarith
  have hlog_le : Real.log (2 / ‖x - y‖) ≤ 2 * Real.log (‖x - y‖⁻¹) := by
    rw [div_eq_mul_inv, Real.log_mul two_ne_zero (inv_ne_zero hxy_pos.ne')]
    have := Real.log_le_log zero_lt_two h2_le
    linarith
  have hN_nn : 0 ≤ √(∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      W1p.value u z ^ 2) + √M := by positivity
  calc |TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) x -
          TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) y|
      ≤ C₀ * (√(∫ z in Metric.ball 0 1, W1p.value u z ^ 2) + √M) * ‖x - y‖ *
          Real.log (2 / ‖x - y‖) := (h hM hσ_meas hσ_bdd hu).2 x hx y hy hne
    _ ≤ C₀ * (√(∫ z in Metric.ball 0 1, W1p.value u z ^ 2) + √M) * ‖x - y‖ *
          (2 * Real.log (‖x - y‖⁻¹)) := by gcongr
    _ = (2 * C₀) * (√(∫ z in Metric.ball 0 1, W1p.value u z ^ 2) + √M) * ‖x - y‖ *
          Real.log (‖x - y‖⁻¹) := by ring

/-- **Literal `ln(‖x - y‖⁻¹)` Log-Lipschitz bound on `ball 0 (1 / 2)` for `‖x - y‖ ≤ 1 / 2`.** -/
theorem exists_logLipschitz_ball_half_of_dist_le_half (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℝ} {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        0 ≤ M → Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ M) →
        IsLocalEnergyMinimizer σ u →
        let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
        let N :=
          √(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2) + √M
        ∀ x ∈ Metric.ball 0 (1 / 2), ∀ y ∈ Metric.ball 0 (1 / 2),
          x ≠ y → ‖x - y‖ ≤ 1 / 2 →
          |uRep x - uRep y| ≤ C * N * ‖x - y‖ * Real.log (‖x - y‖⁻¹) := by
  obtain ⟨C, hC, h⟩ := exists_logLipschitz_closedBall_half_of_dist_le_half n
  exact ⟨C, hC, fun hM hσ hbdd hu x hx y hy hne hle ↦
    h hM hσ hbdd hu x (Metric.ball_subset_closedBall hx) y (Metric.ball_subset_closedBall hy)
      hne hle⟩

/-- Autonomous-potential specialization of `exists_logLipschitz_ball_half_of_dist_le_half`. -/
theorem exists_logLipschitz_ball_half_of_dist_le_half_autonomous (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℝ} {σ : ℝ → ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        0 ≤ M → Measurable σ → (∀ t, |σ t| ≤ M) →
        IsLocalEnergyMinimizer (fun _ ↦ σ) u →
        let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
        let N :=
          √(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2) + √M
        ∀ x ∈ Metric.ball 0 (1 / 2), ∀ y ∈ Metric.ball 0 (1 / 2),
          x ≠ y → ‖x - y‖ ≤ 1 / 2 →
          |uRep x - uRep y| ≤ C * N * ‖x - y‖ * Real.log (‖x - y‖⁻¹) := by
  obtain ⟨C, hC, h⟩ := exists_logLipschitz_ball_half_of_dist_le_half n
  exact ⟨C, hC, fun {M σ u} hM hσ hbdd hu ↦
    h (σ := fun _ ↦ σ) hM (hσ.comp measurable_snd) (fun _ ↦ hbdd) hu⟩

/-- **Unconditional literal `ln(‖x - y‖⁻¹)` Log-Lipschitz bound on `ball 0 (1 / 4)`.** -/
theorem exists_logLipschitz_ball_quarter (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℝ} {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        0 ≤ M → Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ M) →
        IsLocalEnergyMinimizer σ u →
        let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
        let N :=
          √(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2) + √M
        ∀ x ∈ Metric.ball 0 (1 / 4), ∀ y ∈ Metric.ball 0 (1 / 4), x ≠ y →
          |uRep x - uRep y| ≤ C * N * ‖x - y‖ * Real.log (‖x - y‖⁻¹) := by
  obtain ⟨C, hC, h⟩ := exists_logLipschitz_ball_half_of_dist_le_half n
  refine ⟨C, hC, fun hM hσ hbdd hu x hx y hy hne ↦ ?_⟩
  have hx' : ‖x‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hy' : ‖y‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hy
  exact h hM hσ hbdd hu x (Metric.ball_subset_ball (by norm_num) hx)
    y (Metric.ball_subset_ball (by norm_num) hy) hne (by linarith [norm_sub_le x y])

/-- Autonomous-potential specialization of `exists_logLipschitz_ball_quarter`. -/
theorem exists_logLipschitz_ball_quarter_autonomous (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℝ} {σ : ℝ → ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        0 ≤ M → Measurable σ → (∀ t, |σ t| ≤ M) →
        IsLocalEnergyMinimizer (fun _ ↦ σ) u →
        let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
        let N :=
          √(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2) + √M
        ∀ x ∈ Metric.ball 0 (1 / 4), ∀ y ∈ Metric.ball 0 (1 / 4), x ≠ y →
          |uRep x - uRep y| ≤ C * N * ‖x - y‖ * Real.log (‖x - y‖⁻¹) := by
  obtain ⟨C, hC, h⟩ := exists_logLipschitz_ball_quarter n
  exact ⟨C, hC, fun {M σ u} hM hσ hbdd hu ↦
    h (σ := fun _ ↦ σ) hM (hσ.comp measurable_snd) (fun _ ↦ hbdd) hu⟩

end LogLipschitzRegularity

/-! ### Non-vacuity and boundary-separation witnesses on `W^{1,2}(B_1(0))` -/

section Witnesses

variable {n : ℕ}

/-- Every affine function `affineW1p (ballOpen 0 1) _ c₀ p` is a local energy minimizer of the
zero potential on `B_1(0)`. -/
theorem isLocalEnergyMinimizer_affineW1p_zero (c₀ : ℝ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ))
      (affineW1p (ballOpen 0 1) (isBounded_ballOpen 0 1) c₀ p) := by
  refine (isLocalEnergyMinimizer_sub_affineW1p_iff (isBounded_ballOpen 0 1) (M := 0)
    measurable_const (fun _ _ ↦ by simp) c₀ p _).2 ?_
  rw [sub_self]
  exact isLocalEnergyMinimizer_zero_zero

/-- On `ball 0 1`, the precise representative of `affineW1p (ballOpen 0 1) _ c₀ p` equals
`x ↦ c₀ + ⟪p, x⟫_ℝ` everywhere. -/
theorem eqOn_preciseRepresentative_affineW1p (c₀ : ℝ)
    (p : EuclideanSpace ℝ (Fin (n + 1))) :
    Set.EqOn
      (TauCeti.MeasureTheory.preciseRepresentative volume
        (W1p.value (affineW1p (ballOpen 0 1) (isBounded_ballOpen 0 1) c₀ p)))
      (fun x ↦ c₀ + ⟪p, x⟫_ℝ)
      (Metric.ball 0 1) :=
  TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn Metric.isOpen_ball
    (W1p.hasWeakFDerivOn _).locallyIntegrableOn
    (value_affineW1p_ae (ballOpen 0 1) (isBounded_ballOpen 0 1) c₀ p)
    (continuous_const.add (innerSL ℝ p).continuous).continuousOn

/-- **Non-vacuity witness:** a nonconstant affine harmonic function `u ∈ W^{1,2}(B_1(0))` jointly
satisfies the local energy minimizer hypothesis with nonconstant interior values and the interior
Log-Lipschitz conclusions on `closedBall 0 (1 / 2)` and `ball 0 (1 / 2)`. -/
theorem exists_nonconstant_affineW1p_logLipschitz_witness (n : ℕ) (c₀ : ℝ) :
    ∃ (p : EuclideanSpace ℝ (Fin (n + 1))) (C₁ C₂ : ℝ),
      p ≠ 0 ∧ 0 < C₁ ∧ 0 < C₂ ∧
      let u := affineW1p (ballOpen 0 1) (isBounded_ballOpen 0 1) c₀ p
      let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
      let N := √(∫ y in Metric.ball 0 1, W1p.value u y ^ 2)
      IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u ∧
      (∃ x ∈ Metric.ball 0 (1 / 2), ∃ y ∈ Metric.ball 0 (1 / 2), uRep x ≠ uRep y) ∧
      (∀ x ∈ Metric.closedBall 0 (1 / 2), ∀ y ∈ Metric.closedBall 0 (1 / 2), x ≠ y →
        |uRep x - uRep y| ≤ C₁ * N * ‖x - y‖ * Real.log (2 / ‖x - y‖)) ∧
      (∀ x ∈ Metric.ball 0 (1 / 2), ∀ y ∈ Metric.ball 0 (1 / 2), x ≠ y → ‖x - y‖ ≤ 1 / 2 →
        |uRep x - uRep y| ≤ C₂ * N * ‖x - y‖ * Real.log (‖x - y‖⁻¹)) := by
  let p : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have hp_norm : ‖p‖ = 1 := by simp [p]
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hp_norm
  obtain ⟨C₁, hC₁, h1⟩ := exists_logLipschitz_closedBall_half_two_div n
  obtain ⟨C₂, hC₂, h2⟩ := exists_logLipschitz_ball_half_of_dist_le_half n
  refine ⟨p, C₁, C₂, hp_ne, hC₁, hC₂, ?_⟩
  let u := affineW1p (ballOpen 0 1) (isBounded_ballOpen 0 1) c₀ p
  have hmin : IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u :=
    isLocalEnergyMinimizer_affineW1p_zero c₀ p
  have heq := eqOn_preciseRepresentative_affineW1p c₀ p
  refine ⟨hmin, ?_, ?_, ?_⟩
  · refine ⟨0, Metric.mem_ball_self (by norm_num), (1 / 4 : ℝ) • p, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_smul, hp_norm, mul_one]
      norm_num
    · have hx0 : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ Metric.ball 0 1 :=
        Metric.mem_ball_self one_pos
      have hx1 : (1 / 4 : ℝ) • p ∈ Metric.ball 0 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, hp_norm, mul_one]; norm_num
      rw [heq hx0, heq hx1]
      dsimp only
      rw [inner_zero_right, add_zero, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hp_norm]
      intro h; linarith
  · intro x hx y hy hne
    simpa [Real.sqrt_zero, add_zero] using
      (h1 le_rfl measurable_const (fun _ _ ↦ by simp) hmin).2 x hx y hy hne
  · intro x hx y hy hne hle
    simpa [Real.sqrt_zero, add_zero] using
      (h2 le_rfl measurable_const (fun _ _ ↦ by simp) hmin) x hx y hy hne hle

/-- **Boundary-separation witness on `W^{1,2}(B_1(0))`:** there exists a nonconstant affine
harmonic local minimizer `u ∈ W^{1,2}(B_1(0))` (`σ ≡ 0`) whose precise representative violates the
unqualified literal `ln(‖x - y‖⁻¹)` inequality on `ball 0 (1 / 2)` for every constant `C : ℝ`. -/
theorem not_forall_logLipschitz_ball_half_literal_w1p (n : ℕ) :
    ∃ u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2,
      IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u ∧
      ∀ C : ℝ, ∃ x ∈ Metric.ball 0 (1 / 2), ∃ y ∈ Metric.ball 0 (1 / 2),
        x ≠ y ∧
        C * √(∫ z in Metric.ball 0 1, W1p.value u z ^ 2) * ‖x - y‖ * Real.log (‖x - y‖⁻¹) <
          |TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) x -
            TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) y| := by
  obtain ⟨v, _, -, hfail⟩ := not_logLipschitz_half_ball_literal
    (E := EuclideanSpace ℝ (Fin (n + 1)))
  let u := affineW1p (ballOpen 0 1) (isBounded_ballOpen 0 1) 0 v
  have heq := eqOn_preciseRepresentative_affineW1p 0 v
  refine ⟨u, isLocalEnergyMinimizer_affineW1p_zero 0 v, fun C ↦ ?_⟩
  let N : ℝ := √(∫ z in Metric.ball 0 1, W1p.value u z ^ 2)
  obtain ⟨x, hx, y, hy, hne, hlt⟩ := hfail (C * N)
  have hx1 : x ∈ Metric.ball 0 1 := Metric.ball_subset_ball (by norm_num) hx
  have hy1 : y ∈ Metric.ball 0 1 := Metric.ball_subset_ball (by norm_num) hy
  refine ⟨x, hx, y, hy, hne, ?_⟩
  dsimp only [N] at hlt
  rw [heq hx1, heq hy1]
  dsimp only
  rwa [zero_add, zero_add]

end Witnesses

end Papers.arxiv_2508_14736

end
