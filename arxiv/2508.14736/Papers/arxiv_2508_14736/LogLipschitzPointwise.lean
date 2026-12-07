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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
public import Papers.arxiv_2508_14736.EnergySetup

import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2508_14736.AffineScaling
import Papers.arxiv_2508_14736.LogLipschitzStep

/-!
# Pointwise Precise-Representative Upgrade of Dyadic Affine Approximation

This module formalizes the pointwise representative upgrade step for Proposition 3.2
(`\label{log lipschitz regularity}`, lines 417–459) in Section 3 of *Borderline regularity in
singular free boundary problems* (`arXiv:2508.14736v1`, `ASTU4-FINAL.tex`), under standard Lean
axioms.

From the almost-everywhere dyadic affine approximation of `LogLipschitzStep`, we show that the
essential oscillation of any local energy minimizer `u ∈ W^{1,2}(B_1(0))` of a bounded potential
vanishes at every interior point of `B_1(0)`, prove that closed-ball averages converge to
`TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)` everywhere in `B_1(0)`, and
upgrade the dyadic affine approximation to everywhere pointwise bounds on concentric closed balls.

## Main declarations (in `namespace Papers.«arxiv-2508.14736»`)

* `tendsto_setAverage_closedBall_preciseRepresentative_of_isLocalEnergyMinimizer`:
  closed-ball averages of `W1p.value u` converge as `ε → 0⁺` to `preciseRepresentative` at every
  `z ∈ B_1(0)`.
* `Papers.«arxiv-2508.14736».exists_dyadic_affine_approx_preciseRepresentative`: everywhere
  pointwise dyadic affine approximation for `preciseRepresentative` around every point of
  `closedBall 0 R` with normalization `‖u‖_{L²(B_1)} + √M`.

## Source correspondence

Corresponds to Section 3, Proposition 3.2 (`\label{log lipschitz regularity}`, `lines 417–459`) of
`ASTU4-FINAL.tex` (`arXiv:2508.14736v1`).

## Formalization notes

* In `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`, Proposition 3.2, line 420), when `σ ≢ 0` with
  `|σ(x, t)| ≤ M`, rescaling into the smallness regime `|σ_*(x, t)| ≤ δ₀` requires amplitude
  `b_s ≳ ‖u‖_{L²(B_1)} + √M`, so the normalization factor is `‖u‖_{L²(B_1)} + √M` (reducing to
  `‖u‖_{L²(B_1)}` when `M = 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Topology

section PointwiseUpgrade

variable {n : ℕ}

private theorem ball_subset_ball_one_of_mem_closedBall {R : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} (hx₀ : x₀ ∈ Metric.closedBall 0 R) :
    Metric.ball x₀ (1 - R) ⊆ Metric.ball 0 1 := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right] at hx₀
  rw [Metric.mem_ball, dist_eq_norm] at hz
  rw [Metric.mem_ball, dist_zero_right]
  calc ‖z‖ = ‖(z - x₀) + x₀‖ := by abel_nf
    _ ≤ ‖z - x₀‖ + ‖x₀‖ := norm_add_le _ _
    _ < (1 - R) + R := add_lt_add_of_lt_of_le hz hx₀
    _ = 1 := sub_add_cancel 1 R

private theorem ae_dyadic_affine_approx_of_mem_closedBall (n : ℕ) {R : ℝ} (hR0 : 0 < R)
    (hR1 : R < 1) :
    ∃ (r₀ K₀ K_a K_b : ℝ),
      0 < r₀ ∧ r₀ ≤ 1 / 8 ∧ 0 < K₀ ∧ 0 < K_a ∧ 0 < K_b ∧
      ∀ {M B : ℝ} {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        0 ≤ M → 0 < B →
        √(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2) + √M ≤ B →
        Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ M) →
        IsLocalEnergyMinimizer σ u →
        ∀ x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
          ∃ (a : ℕ → ℝ) (b : ℕ → EuclideanSpace ℝ (Fin (n + 1))),
            a 0 = 0 ∧ b 0 = 0 ∧
            (∀ k : ℕ, |a (k + 1) - a k| ≤ K_a * B * r₀ ^ k) ∧
            (∀ k : ℕ, ‖b (k + 1) - b k‖ ≤ K_b * B) ∧
            (∀ k : ℕ,
              ∀ᵐ z ∂volume.restrict (Metric.ball x₀ (((1 - R) / 2) * r₀ ^ k)),
                |W1p.value u z - (a k + ⟪b k, z - x₀⟫_ℝ)| ≤ K₀ * B * r₀ ^ k) := by
  let ρ : ℝ := 1 - R
  have hρ0 : 0 < ρ := sub_pos.2 hR1
  have hρ1 : ρ ≤ 1 := by dsimp [ρ]; linarith
  let ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  have hω : 0 < ω := Metric.measureReal_ball_pos volume 0 one_pos
  obtain ⟨r₀, δ₀, C_a, C_b, C₀, hr₀_pos, hr₀_le, hδ₀_pos, _, hCa, hCb, hC₀, hdyad⟩ :=
    exists_dyadic_affine_approx n
  let L_R : ℝ := max (1 / √δ₀) (1 / √(ω * ρ ^ (n + 1)))
  have hLR_pos : 0 < L_R := lt_max_of_lt_left (by positivity)
  refine ⟨r₀, L_R * C₀, L_R * C_a, L_R * C_b / ρ, hr₀_pos, hr₀_le,
    by positivity, by positivity, by positivity, ?_⟩
  intro M B σ u hM hB hNB hσ_meas hσ_bdd hu x₀ hx₀
  have hsub : Metric.ball x₀ ρ ⊆ Metric.ball 0 1 := ball_subset_ball_one_of_mem_closedBall hx₀
  have hball : ballOpen x₀ ρ ≤ ballOpen 0 1 := hsub
  let b_s : ℝ := L_R * B
  have hbs_pos : 0 < b_s := mul_pos hLR_pos hB
  let v : W1p volume (ballOpen 0 1) 2 := rescaleW1p x₀ hρ0 hbs_pos (W1p.restrictL hball u)
  let σ_s : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ :=
    fun x t ↦ (ρ / b_s) ^ 2 * σ (x₀ + ρ • x) (b_s * t)
  have hv_min : IsLocalEnergyMinimizer σ_s v :=
    isLocalEnergyMinimizer_rescaleW1p_restrictL x₀ hρ0 hbs_pos hball hu
  have hσs_meas : Measurable (Function.uncurry σ_s) :=
    measurable_const.mul (hσ_meas.comp
      ((measurable_const.add (measurable_fst.const_smul ρ)).prodMk
        (measurable_snd.const_mul b_s)))
  have hM_le_bs : M ≤ δ₀ * b_s ^ 2 := by
    have hsqrtM : √M ≤ B := (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hNB
    have h1 : (1 / √δ₀) * √M ≤ b_s :=
      mul_le_mul (le_max_left _ _) hsqrtM (Real.sqrt_nonneg _) hLR_pos.le
    have h2 : √M ≤ √δ₀ * b_s := by
      have hδs : 0 < √δ₀ := Real.sqrt_pos.2 hδ₀_pos
      rw [mul_comm]
      exact (div_le_iff₀ hδs).1 (by simpa [one_div, inv_mul_eq_div] using h1)
    calc M = √M ^ 2 := (Real.sq_sqrt hM).symm
      _ ≤ (√δ₀ * b_s) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg M]) h2
      _ = δ₀ * b_s ^ 2 := by rw [mul_pow, Real.sq_sqrt hδ₀_pos.le]
  have hσs_bdd : ∀ x t, |σ_s x t| ≤ δ₀ := fun x t ↦ by
    dsimp only [σ_s]
    have hρ_div : (ρ / b_s) ^ 2 ≤ (b_s ^ 2)⁻¹ := by
      rw [div_pow, inv_eq_one_div]
      exact div_le_div_of_nonneg_right (pow_le_one₀ hρ0.le hρ1) (sq_nonneg b_s)
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc (ρ / b_s) ^ 2 * |σ (x₀ + ρ • x) (b_s * t)| ≤ (b_s ^ 2)⁻¹ * M :=
          mul_le_mul hρ_div (hσ_bdd _ _) (abs_nonneg _) (inv_nonneg.2 (sq_nonneg b_s))
      _ ≤ (b_s ^ 2)⁻¹ * (δ₀ * b_s ^ 2) := mul_le_mul_of_nonneg_left hM_le_bs (by positivity)
      _ = δ₀ := by rw [mul_comm δ₀, inv_mul_cancel_left₀ (pow_ne_zero 2 hbs_pos.ne')]
  have hv_l2 : ∫ x in Metric.ball 0 1, W1p.value v x ^ 2 ≤ ω := by
    rw [setIntegral_value_rescaleW1p_restrictL_sq x₀ hρ0 hbs_pos hball u]
    have hint_B1 : IntegrableOn (fun y ↦ W1p.value u y ^ 2) (Metric.ball 0 1) volume :=
      (Lp.memLp (W1p.value u)).integrable_sq
    have hmono : ∫ y in Metric.ball x₀ ρ, W1p.value u y ^ 2 ≤
        ∫ y in Metric.ball 0 1, W1p.value u y ^ 2 :=
      setIntegral_mono_set hint_B1 (ae_of_all _ fun _ ↦ sq_nonneg _) hsub.eventuallySubset
    have hint_nn : 0 ≤ ∫ y in Metric.ball 0 1, W1p.value u y ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hsqrt_u : √(∫ y in Metric.ball 0 1, W1p.value u y ^ 2) ≤ B :=
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hNB
    have hu_B2 : ∫ y in Metric.ball 0 1, W1p.value u y ^ 2 ≤ B ^ 2 := by
      rw [← Real.sq_sqrt hint_nn]
      exact sq_le_sq' (by linarith [Real.sqrt_nonneg (∫ y in Metric.ball 0 1, W1p.value u y ^ 2)])
        hsqrt_u
    have hB_le_bs : B ^ 2 ≤ ω * (ρ ^ (n + 1) * b_s ^ 2) := by
      have hden : 0 < √(ω * ρ ^ (n + 1)) := Real.sqrt_pos.2 (mul_pos hω (pow_pos hρ0 _))
      have h1 : 1 / √(ω * ρ ^ (n + 1)) * B ≤ b_s :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hB.le
      have h2 : B ≤ √(ω * ρ ^ (n + 1)) * b_s := by
        rw [mul_comm]
        exact (div_le_iff₀ hden).1 (by simpa [one_div, inv_mul_eq_div] using h1)
      calc B ^ 2 ≤ (√(ω * ρ ^ (n + 1)) * b_s) ^ 2 := sq_le_sq' (by linarith) h2
        _ = ω * (ρ ^ (n + 1) * b_s ^ 2) := by
            rw [mul_pow, Real.sq_sqrt (mul_pos hω (pow_pos hρ0 _)).le, mul_assoc]
    calc (ρ ^ (n + 1) * b_s ^ 2)⁻¹ * ∫ y in Metric.ball x₀ ρ, W1p.value u y ^ 2
        ≤ (ρ ^ (n + 1) * b_s ^ 2)⁻¹ * (ω * (ρ ^ (n + 1) * b_s ^ 2)) :=
          mul_le_mul_of_nonneg_left (hmono.trans hu_B2 |>.trans hB_le_bs) (by positivity)
      _ = ω := by rw [mul_comm ω, inv_mul_cancel_left₀ (by positivity)]
  obtain ⟨α, β, hα0, hβ0, -, -, hα_step, hβ_step, hv_inf⟩ :=
    hdyad hσs_meas hσs_bdd hv_min hv_l2
  refine ⟨fun k ↦ b_s * α k, fun k ↦ (b_s / ρ) • β k,
    by simp [hα0], by simp [hβ0], fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · have hsub_eq : b_s * α (k + 1) - b_s * α k = b_s * (α (k + 1) - α k) := by ring
    rw [hsub_eq, abs_mul, abs_of_pos hbs_pos]
    calc b_s * |α (k + 1) - α k| ≤ b_s * (C_a * r₀ ^ k) :=
          mul_le_mul_of_nonneg_left (hα_step k) hbs_pos.le
      _ = L_R * C_a * B * r₀ ^ k := by dsimp [b_s]; ring
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (div_nonneg hbs_pos.le hρ0.le)]
    calc b_s / ρ * ‖β (k + 1) - β k‖ ≤ b_s / ρ * C_b :=
          mul_le_mul_of_nonneg_left (hβ_step k) (by positivity)
      _ = L_R * C_b / ρ * B := by dsimp [b_s]; ring
  · have hs1 : (1 / 2 : ℝ) * r₀ ^ k ≤ 1 := by
      have hrk1 : r₀ ^ k ≤ 1 := pow_le_one₀ hr₀_pos.le (hr₀_le.trans (by norm_num))
      linarith
    have htr := ae_abs_sub_affine_of_rescaleW1p_restrictL x₀ hρ0 hbs_pos hs1 hball u
      (α k) (β k) (hv_inf k)
    have hrad : ρ * ((1 / 2) * r₀ ^ k) = ((1 - R) / 2) * r₀ ^ k := by dsimp [ρ]; ring
    rw [hrad] at htr
    filter_upwards [htr] with z hz
    calc |W1p.value u z - (b_s * α k + ⟪(b_s / ρ) • β k, z - x₀⟫_ℝ)|
        ≤ b_s * (C₀ * r₀ ^ k) := hz
      _ = L_R * C₀ * B * r₀ ^ k := by dsimp [b_s]; ring

private theorem norm_seq_le_mul_nat {E : Type*} [NormedAddCommGroup E] {b : ℕ → E} {K : ℝ}
    (hb0 : b 0 = 0) (hstep : ∀ k : ℕ, ‖b (k + 1) - b k‖ ≤ K) (k : ℕ) :
    ‖b k‖ ≤ (k : ℝ) * K := by
  induction k with
  | zero => simp [hb0]
  | succ k ih =>
    calc ‖b (k + 1)‖ = ‖(b (k + 1) - b k) + b k‖ := by abel_nf
      _ ≤ ‖b (k + 1) - b k‖ + ‖b k‖ := norm_add_le _ _
      _ ≤ K + (k : ℝ) * K := add_le_add (hstep k) ih
      _ = ((k + 1 : ℕ) : ℝ) * K := by push_cast; ring

/-- At every interior point `z ∈ B_1(0)`, the closed-ball averages of a local energy minimizer
`u ∈ W^{1,2}(B_1(0))` of a bounded potential converge as `ε → 0⁺` to its precise representative. -/
theorem tendsto_setAverage_closedBall_preciseRepresentative_of_isLocalEnergyMinimizer
    {M : ℝ} {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2}
    (hM : 0 ≤ M) (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    (hu : IsLocalEnergyMinimizer σ u)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ Metric.ball 0 1) :
    Tendsto (fun ε ↦ ⨍ y in Metric.closedBall z ε, W1p.value u y) (𝓝[>] 0)
      (𝓝 (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) z)) := by
  have hz_lt : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz
  let R : ℝ := (‖z‖ + 1) / 2
  have hR0 : 0 < R := by dsimp [R]; positivity
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hz_mem : z ∈ Metric.closedBall 0 R := by
    rw [Metric.mem_closedBall, dist_zero_right]; dsimp [R]; linarith
  obtain ⟨r₀, K₀, _, K_b, hr₀_pos, hr₀_le, hK₀, _, hKb, hae_fn⟩ :=
    ae_dyadic_affine_approx_of_mem_closedBall n hR0 hR1
  let B : ℝ :=
    √(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2) + √M + 1
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨a, b, _, hb0, _, hb_step, hae⟩ :=
    hae_fn hM hB (by dsimp [B]; linarith) hσ_meas hσ_bdd hu z hz_mem
  have : IsFiniteMeasure (volume.restrict (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :
      Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 (volume_ballOpen_ne_top 0 1)
  have hint : IntegrableAtFilter (W1p.value u) (𝓝 z) volume :=
    ⟨Metric.ball 0 1, Metric.isOpen_ball.mem_nhds hz,
      (Lp.memLp (W1p.value u)).integrable one_le_two⟩
  refine TauCeti.MeasureTheory.tendsto_setAverage_closedBall_preciseRepresentative hint ?_
  intro ε hε
  let M_osc : ℝ := K₀ * B + K_b * B * ((1 - R) / 2)
  have hM_osc : 0 < M_osc := by
    have : 0 < 1 - R := sub_pos.2 hR1
    dsimp [M_osc]; positivity
  obtain ⟨k, hk_lt⟩ := exists_pow_lt_of_lt_one (div_pos hε hM_osc) (by norm_num : (1 / 4 : ℝ) < 1)
  refine ⟨((1 - R) / 2) * r₀ ^ k, mul_pos (div_pos (sub_pos.2 hR1) zero_lt_two) (pow_pos hr₀_pos k),
    a k, ?_⟩
  filter_upwards [hae k, self_mem_ae_restrict measurableSet_ball] with y hy hy_ball
  rw [Metric.mem_closedBall, Real.dist_eq]
  rw [Metric.mem_ball, dist_eq_norm] at hy_ball
  have hbk : ‖b k‖ ≤ (k : ℝ) * (K_b * B) := norm_seq_le_mul_nat hb0 hb_step k
  have hk_pow : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have h2r₀ : 2 * r₀ ≤ 1 / 4 := by linarith
  have hrk_le : r₀ ^ k ≤ (1 / 4 : ℝ) ^ k :=
    pow_le_pow_left₀ hr₀_pos.le (hr₀_le.trans (by norm_num)) k
  have hkrk_le : (k : ℝ) * r₀ ^ k ≤ (1 / 4 : ℝ) ^ k := by
    calc (k : ℝ) * r₀ ^ k ≤ (2 : ℝ) ^ k * r₀ ^ k :=
          mul_le_mul_of_nonneg_right hk_pow (pow_nonneg hr₀_pos.le k)
      _ = (2 * r₀) ^ k := (mul_pow 2 r₀ k).symm
      _ ≤ (1 / 4 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) h2r₀ k
  have hinner : |⟪b k, y - z⟫_ℝ| ≤ K_b * B * ((1 - R) / 2) * (1 / 4 : ℝ) ^ k := by
    calc |⟪b k, y - z⟫_ℝ| ≤ ‖b k‖ * ‖y - z‖ := abs_real_inner_le_norm _ _
      _ ≤ ((k : ℝ) * (K_b * B)) * (((1 - R) / 2) * r₀ ^ k) :=
          mul_le_mul hbk hy_ball.le (norm_nonneg _) (by positivity)
      _ = K_b * B * ((1 - R) / 2) * ((k : ℝ) * r₀ ^ k) := by ring
      _ ≤ K_b * B * ((1 - R) / 2) * (1 / 4 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left hkrk_le (by have := sub_pos.2 hR1; positivity)
  have htot : |W1p.value u y - a k| ≤ M_osc * (1 / 4 : ℝ) ^ k := by
    have htri : |W1p.value u y - a k| ≤
        |W1p.value u y - (a k + ⟪b k, y - z⟫_ℝ)| + |⟪b k, y - z⟫_ℝ| := by
      calc |W1p.value u y - a k|
          = |(W1p.value u y - (a k + ⟪b k, y - z⟫_ℝ)) + ⟪b k, y - z⟫_ℝ| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h1 : K₀ * B * r₀ ^ k ≤ K₀ * B * (1 / 4 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left hrk_le (by positivity)
    dsimp [M_osc]; linarith
  exact (htot.trans_eq (mul_comm _ _)).trans ((lt_div_iff₀ hM_osc).1 hk_lt).le

private theorem abs_preciseRepresentative_sub_affine_le_of_ae
    {M : ℝ} {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2}
    (hM : 0 ≤ M) (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    (hu : IsLocalEnergyMinimizer σ u)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {s L : ℝ}
    (hsub : Metric.ball x₀ s ⊆ Metric.ball 0 1)
    (α : ℝ) (β : EuclideanSpace ℝ (Fin (n + 1)))
    (hae : ∀ᵐ y ∂volume.restrict (Metric.ball x₀ s),
      |W1p.value u y - (α + ⟪β, y - x₀⟫_ℝ)| ≤ L)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ Metric.ball x₀ s) :
    |TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) z -
      (α + ⟪β, z - x₀⟫_ℝ)| ≤ L := by
  have hz_B1 : z ∈ Metric.ball 0 1 := hsub hz
  have hlim := tendsto_setAverage_closedBall_preciseRepresentative_of_isLocalEnergyMinimizer
    hM hσ_meas hσ_bdd hu hz_B1
  have : IsFiniteMeasure (volume.restrict (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :
      Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 (volume_ballOpen_ne_top 0 1)
  have hint : IntegrableAtFilter (W1p.value u) (𝓝 z) volume :=
    ⟨Metric.ball 0 1, Metric.isOpen_ball.mem_nhds hz_B1,
      (Lp.memLp (W1p.value u)).integrable one_le_two⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hs_dist : 0 < s - dist z x₀ := sub_pos.2 (Metric.mem_ball.1 hz)
  let δ : ℝ := min ((s - dist z x₀) / 2) (ε / (‖β‖ + 1))
  have hδ_pos : 0 < δ := lt_min (half_pos hs_dist) (div_pos hε (by positivity))
  have hball_sub : Metric.ball z δ ⊆ Metric.ball x₀ s := fun y hy ↦ by
    rw [Metric.mem_ball] at hy ⊢
    have h1 : δ ≤ (s - dist z x₀) / 2 := min_le_left _ _
    linarith [dist_triangle y z x₀]
  have hae_mem : ∀ᵐ y ∂volume.restrict (Metric.ball z δ),
      W1p.value u y ∈ Metric.closedBall (α + ⟪β, z - x₀⟫_ℝ) (L + ε) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hball_sub hae,
      self_mem_ae_restrict measurableSet_ball] with y hy hy_δ
    rw [Metric.mem_closedBall, Real.dist_eq]
    rw [Metric.mem_ball, dist_eq_norm] at hy_δ
    have hid : W1p.value u y - (α + ⟪β, z - x₀⟫_ℝ) =
        (W1p.value u y - (α + ⟪β, y - x₀⟫_ℝ)) + ⟪β, y - z⟫_ℝ := by
      have hsub_v : y - x₀ = (y - z) + (z - x₀) := by abel
      rw [hsub_v, inner_add_right]; ring
    have hinner : |⟪β, y - z⟫_ℝ| ≤ ε := by
      have hδ_le : δ ≤ ε / (‖β‖ + 1) := min_le_right _ _
      calc |⟪β, y - z⟫_ℝ| ≤ ‖β‖ * ‖y - z‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖β‖ + 1) * δ := mul_le_mul (by linarith) hy_δ.le (norm_nonneg _) (by positivity)
        _ ≤ (‖β‖ + 1) * (ε / (‖β‖ + 1)) := mul_le_mul_of_nonneg_left hδ_le (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    rw [hid]
    exact (abs_add_le _ _).trans (add_le_add hy hinner)
  have hmem := TauCeti.MeasureTheory.preciseRepresentative_mem
    (convex_closedBall _ _) isClosed_closedBall hδ_pos hint hae_mem hlim
  rwa [Metric.mem_closedBall, Real.dist_eq] at hmem

/-- **Everywhere dyadic affine approximation for the precise representative** around any point of
`closedBall 0 R` (`0 < R < 1`). -/
theorem exists_dyadic_affine_approx_preciseRepresentative (n : ℕ) {R : ℝ} (hR0 : 0 < R)
    (hR1 : R < 1) :
    ∃ (r₀ K₀ K_a K_b : ℝ),
      0 < r₀ ∧ r₀ ≤ 1 / 8 ∧ 0 < K₀ ∧ 0 < K_a ∧ 0 < K_b ∧
      ∀ {M B : ℝ} {σ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
        {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
        0 ≤ M → 0 < B →
        √(∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2) + √M ≤ B →
        Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ M) →
        IsLocalEnergyMinimizer σ u →
        ∀ x₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R,
          ∃ (a : ℕ → ℝ) (b : ℕ → EuclideanSpace ℝ (Fin (n + 1))),
            a 0 = 0 ∧ b 0 = 0 ∧
            (∀ k : ℕ, |a (k + 1) - a k| ≤ K_a * B * r₀ ^ k) ∧
            (∀ k : ℕ, ‖b (k + 1) - b k‖ ≤ K_b * B) ∧
            (∀ k : ℕ, ∀ z ∈ Metric.ball x₀ (((1 - R) / 2) * r₀ ^ k),
              |TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) z -
                (a k + ⟪b k, z - x₀⟫_ℝ)| ≤ K₀ * B * r₀ ^ k) := by
  obtain ⟨r₀, K₀, K_a, K_b, hr₀_pos, hr₀_le, hK₀, hKa, hKb, hae_fn⟩ :=
    ae_dyadic_affine_approx_of_mem_closedBall n hR0 hR1
  refine ⟨r₀, K₀, K_a, K_b, hr₀_pos, hr₀_le, hK₀, hKa, hKb, ?_⟩
  intro M B σ u hM hB hNB hσ_meas hσ_bdd hu x₀ hx₀
  obtain ⟨a, b, ha0, hb0, ha_step, hb_step, hae⟩ := hae_fn hM hB hNB hσ_meas hσ_bdd hu x₀ hx₀
  refine ⟨a, b, ha0, hb0, ha_step, hb_step, fun k z hz ↦ ?_⟩
  have hrk1 : r₀ ^ k ≤ 1 := pow_le_one₀ hr₀_pos.le (hr₀_le.trans (by norm_num))
  have hsub_k : Metric.ball x₀ (((1 - R) / 2) * r₀ ^ k) ⊆ Metric.ball 0 1 :=
    (Metric.ball_subset_ball (by have := sub_pos.2 hR1; nlinarith)).trans
      (ball_subset_ball_one_of_mem_closedBall hx₀)
  exact abs_preciseRepresentative_sub_affine_le_of_ae hM hσ_meas hσ_bdd hu hsub_k
    (a k) (b k) (hae k) hz

end PointwiseUpgrade

end Papers.arxiv_2508_14736

end
