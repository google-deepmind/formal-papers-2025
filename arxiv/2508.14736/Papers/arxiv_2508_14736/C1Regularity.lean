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

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
public import Papers.arxiv_2508_14736.EnergySetup
public import Papers.arxiv_2508_14736.ModulusOfContinuity

import Mathlib.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import Papers.arxiv_2508_14736.AffineScaling
import Papers.arxiv_2508_14736.C1Renormalization
import Papers.arxiv_2508_14736.FlatnessAndLipschitz
import Papers.arxiv_2508_14736.HarmonicDecay
import Papers.arxiv_2508_14736.HarmonicReplacement
import Papers.arxiv_2508_14736.OnePhaseTruncation
import Papers.arxiv_2508_14736.TwoPhaseHolder
import Papers.arxiv_2508_14736.TwoPhaseHolderStep

/-!
# $C^1$ Regularity at the Free Boundary and Alt–Phillips Hölder Growth

This module formalizes Theorem 5.1 (`\label{C1 regularity at free boundary}`, lines 595–719) and
Remark 5.1 (`\label{rem}`, lines 721–751) in Section 5 of *Borderline regularity in singular free
boundary problems* (`arXiv:2508.14736v1`, `ASTU4-FINAL.tex`), under standard Lean axioms.

Combining the universal flatness lemma of `FlatnessAndLipschitz`, one-phase Stampacchia clamping
of `OnePhaseTruncation`, and the nonlinear renormalization algorithm and uniform-in-normalization
potential majorant of `C1Renormalization`, we prove:
1. $C^1$ regularity with a universal modulus of continuity `ω` depending only on `n`, `M`, and `σ`
   at every interior zero point and every one-phase free-boundary point
   `x₀ ∈ ∂{u > 0} ∩ B_{1/2}(0)` (`exists_c1_regularity_at_zero_point`,
   `exists_c1_regularity_at_freeBoundary`).
2. Fréchet differentiability with vanishing derivative `HasFDerivAt uRep 0 x₀` at every interior
   zero point and every one-phase free-boundary point
   (`hasFDerivAt_zero_of_c1_regularity_at_zero_point`,
   `hasFDerivAt_zero_of_c1_regularity_at_freeBoundary`).
3. The explicit Alt–Phillips $C^{1, \gamma / (2 - \gamma)}$ growth estimate
   `|uRep x| ≤ 4 ‖x‖ ^ (2 / (2 - γ))` when `σ(t) = δ t ^ γ` on `[0, 1]` with `0 < γ ≤ 1`
   (`exists_c1_holder_growth_at_freeBoundary`).
4. A self-contained zero-minimizer non-vacuity witness (`exists_c1_regularity_witness_zero`).

## Main declarations (in `namespace Papers.«arxiv-2508.14736»`)

* `Papers.«arxiv-2508.14736».exists_c1_regularity_at_zero_point`,
  `Papers.«arxiv-2508.14736».exists_c1_regularity_at_freeBoundary`:
  $C^1$ regularity with a universal modulus of continuity `ω` at interior zero points and
  one-phase free-boundary points.
* `Papers.«arxiv-2508.14736».hasFDerivAt_zero_of_c1_regularity_at_zero_point`,
  `Papers.«arxiv-2508.14736».hasFDerivAt_zero_of_c1_regularity_at_freeBoundary`:
  vanishing Fréchet derivative at interior zero points and one-phase free-boundary points.
* `Papers.«arxiv-2508.14736».exists_c1_holder_growth_at_freeBoundary`:
  sharp Alt–Phillips $C^{1, \gamma / (2 - \gamma)}$ growth for `σ(t) = δ t ^ γ` (`0 < γ ≤ 1`).
* `Papers.«arxiv-2508.14736».exists_c1_regularity_witness_zero`:
  non-vacuity witness on `W^{1,2}(B_1(0))`.

## Source correspondence

Corresponds to Section 5 of `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`):
* Theorem 5.1 (`\label{C1 regularity at free boundary}`, lines 595–719):
  `exists_c1_regularity_at_zero_point`, `exists_c1_regularity_at_freeBoundary`,
  `hasFDerivAt_zero_of_c1_regularity_at_zero_point`,
  `hasFDerivAt_zero_of_c1_regularity_at_freeBoundary`.
* Remark 5.1 (`\label{rem}`, lines 721–751): `exists_c1_holder_growth_at_freeBoundary`.

## Formalization notes

* In `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`, Section 5, proof of Theorem 5.1, lines 606 and
  631–684), the initial rescaling uses radius `2⁻¹` (which can leave `B_{3/4}(0)` when
  `‖x₀‖ ∈ (1/4, 1/2)`), and the renormalization algorithm requires a uniform-in-normalization
  potential majorant so that `ω` is independent of `u`, `M_u`, and `x₀`. Rescaling by radius `1/4`
  and dominating the rescaled potential by `c1UniformPotential δ M σ` proves the exact stated
  estimate on `B_{1/4}(x₀)` with `ω` depending only on `n`, `M`, and `σ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.MeasureTheory
  TopologicalSpace
open scoped ENNReal Topology

/-! ### 1. Core Dyadic Renormalization and Zero-Potential Helpers -/

section C1Helpers

variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

private lemma ballOpen_quarter_le_three_quarters {x₀ : Euc}
    (hx₀ : x₀ ∈ Metric.ball (0 : Euc) (1 / 2)) :
    ballOpen x₀ (1 / 4) ≤ ballOpen (0 : Euc) (3 / 4) := by
  intro y hy
  simp only [Metric.mem_ball] at hx₀ hy ⊢
  calc dist y 0 ≤ dist y x₀ + dist x₀ 0 := dist_triangle y x₀ 0
    _ < 1 / 4 + 1 / 2 := add_lt_add hy hx₀
    _ = 3 / 4 := by norm_num

private lemma eq_zero_on_ball_three_quarters_of_zero_potential
    {σ : ℝ → ℝ} (hσ0 : ∀ t, σ t = 0)
    {u : W1p volume (ballOpen (0 : Euc) 1) 2}
    (hu : IsLocalEnergyMinimizer (fun _ ↦ σ) u)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) 1), 0 ≤ W1p.value u x)
    {x₀ : Euc} (hx₀ : x₀ ∈ Metric.ball (0 : Euc) (3 / 4))
    (hu_zero : preciseRepresentative volume (W1p.value u) x₀ = 0) :
    EqOn (preciseRepresentative volume (W1p.value u)) 0 (Metric.ball (0 : Euc) (3 / 4)) := by
  let B34 : Opens Euc := ballOpen (0 : Euc) (3 / 4)
  have hB34 : B34 ≤ ballOpen (0 : Euc) 1 := ballOpen_mono (by norm_num)
  let u' : W1p volume B34 2 := W1p.restrictL hB34 u
  obtain ⟨h, hh⟩ :=
    exists_isHarmonicReplacement_of_subset_ball (by rfl : (B34 : Set Euc) ⊆ Metric.ball 0 (3 / 4))
      u'
  have hsub_mem : h - u' ∈ w1p0Submodule volume B34 2 := by
    have hneg := (ClosedSubmodule.mem_toSubmodule_iff _ _).1
      ((w1p0Submodule volume B34 2).neg_mem
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hh.sub_mem_w1p0Submodule))
    simpa [neg_sub] using hneg
  have hmin := (isEnergyMinimizer_iff (fun _ ↦ σ) u').1
    ((isLocalEnergyMinimizer_iff _ _).1 hu B34 hB34) h hsub_mem
  have hσ_eq : (fun (_ : Euc) (t : ℝ) ↦ σ t) = fun _ _ ↦ (0 : ℝ) := by ext _ t; exact hσ0 t
  rw [hσ_eq, dirichletPotentialEnergy_zero_potential,
    dirichletPotentialEnergy_zero_potential] at hmin
  have hpyth := hh.setIntegral_norm_gradient_sub_sq_eq
  dsimp only [B34] at hmin hpyth
  simp only [coe_ballOpen] at hmin hpyth
  have hgrad_le : ∫ x in Metric.ball (0 : Euc) (3 / 4),
      ‖W1p.gradient u' x - W1p.gradient h x‖ ^ 2 ≤ 0 := by linarith
  have hval_sq_le : ∫ x in Metric.ball (0 : Euc) (3 / 4),
      (W1p.value u' x - W1p.value h x) ^ 2 ≤ 0 :=
    (setIntegral_value_sub_sq_le_of_sub_mem_w1p0 hh.sub_mem_w1p0Submodule).trans
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hgrad_le)
  have hint_sq : Integrable (fun x ↦ (W1p.value u' x - W1p.value h x) ^ 2)
      (volume.restrict (Metric.ball (0 : Euc) (3 / 4))) :=
    ((Lp.memLp (W1p.value u')).sub (Lp.memLp (W1p.value h))).integrable_sq
  have hval_sq_eq : ∫ x in Metric.ball (0 : Euc) (3 / 4),
      (W1p.value u' x - W1p.value h x) ^ 2 = 0 :=
    le_antisymm hval_sq_le (integral_nonneg fun _ ↦ sq_nonneg _)
  have hu'_ae_h : (W1p.value u' : Euc → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : Euc) (3 / 4))]
      W1p.value h := by
    have hsq0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).1 hval_sq_eq
    filter_upwards [hsq0] with x hx
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hx)
  obtain ⟨hRep, hRep_harm, hRep_ae⟩ := hh.exists_harmonicOnNhd_ae_eq
  have hrep_ae_hRep :
      preciseRepresentative volume (W1p.value u) =ᵐ[volume.restrict (B34 : Set Euc)] hRep := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hB34 (W1p.ae_eq_preciseRepresentative u),
      W1p.value_restrictL_ae hB34 u, hu'_ae_h, hRep_ae] with x h1 h2 h3 h4
    rw [← h1, ← h2, h3, h4]
  have hσ_meas : Measurable (Function.uncurry fun (_ : Euc) (t : ℝ) ↦ σ t) := by
    rw [show (Function.uncurry fun (_ : Euc) (t : ℝ) ↦ σ t) = fun _ ↦ (0 : ℝ) by
      ext p; exact hσ0 p.2]
    exact measurable_const
  have hσ_bdd : ∀ (x : Euc) (t : ℝ), |σ t| ≤ 0 := fun _ t ↦ by simp [hσ0 t]
  have hu_cont : ContinuousOn (preciseRepresentative volume (W1p.value u))
      (Metric.ball (0 : Euc) (3 / 4)) :=
    (continuousOn_preciseRepresentative_of_isLocalEnergyMinimizer hσ_meas hσ_bdd hu).mono
      (Metric.ball_subset_ball (by norm_num))
  have hu_harm : HarmonicOnNhd (preciseRepresentative volume (W1p.value u))
      (Metric.ball (0 : Euc) (3 / 4)) :=
    (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) (Ω := B34) hu_cont).2
      (hRep_harm.weaklyHarmonicOn.congr_ae hrep_ae_hRep.symm)
  have hu_nn_pt : ∀ z ∈ Metric.ball (0 : Euc) (3 / 4),
      0 ≤ preciseRepresentative volume (W1p.value u) z := fun z hz ↦
    preciseRepresentative_nonneg_of_ae_nonneg hσ_meas hσ_bdd hu hu_nn z (hB34 hz)
  exact TauCeti.eq_zero_on_of_harmonicOnNhd_of_nonneg_of_eq_zero_of_isOpen
    Metric.isOpen_ball hx₀ (convex_ball (0 : Euc) (3 / 4)).isPreconnected hu_harm hu_nn_pt hu_zero

/-- Core dyadic $C^1$ renormalization induction: given a normalized nonnegative local energy
minimizer `v` on `B_1(0)` whose autonomous potential `σ̃` vanishes at `0` and is dominated on
`[0, 1]` by a modulus of continuity `σ_maj` satisfying `σ_maj 1 ≤ δ`, we obtain
`vRep(y) ≤ 2⁻¹ ^ k * c1RenormProd δ σ_maj k` on every dyadic ball `B_{2⁻¹ ^ k}(0)`. -/
private lemma dyadic_c1_bound_of_majorized_autonomous {δ : ℝ}
    (hflat : ∀ {σ : ℝ → ℝ},
      Measurable σ →
      (∀ t, |σ t| ≤ δ) →
      ∀ {u : W1p volume (ballOpen (0 : Euc) 1) 2},
        IsLocalEnergyMinimizer (fun _ ↦ σ) u →
        (∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) 1),
          0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1) →
        preciseRepresentative volume (W1p.value u) 0 = 0 →
        ∀ x ∈ Metric.closedBall (0 : Euc) (1 / 2),
          preciseRepresentative volume (W1p.value u) x ≤ 1 / 4)
    {σ_maj σ0 : ℝ → ℝ} {M0 : ℝ}
    (hσ_maj : IsModulusOfContinuity σ_maj) (hσ_maj1 : σ_maj 1 ≤ δ)
    (hσ0_meas : Measurable σ0) (hσ0_bdd : ∀ t, |σ0 t| ≤ M0)
    (hσ0_zero : σ0 0 = 0) (hσ0_dom : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ σ0 t ∧ σ0 t ≤ σ_maj t)
    {v : W1p volume (ballOpen (0 : Euc) 1) 2}
    (hv_min : IsLocalEnergyMinimizer (fun _ ↦ σ0) v)
    (hv_range : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) 1),
      0 ≤ W1p.value v x ∧ W1p.value v x ≤ 1)
    (hv_zero : preciseRepresentative volume (W1p.value v) 0 = 0) :
    ∀ k : ℕ, ∀ y ∈ Metric.ball (0 : Euc) ((2⁻¹ : ℝ) ^ k),
      preciseRepresentative volume (W1p.value v) y ≤ (2⁻¹ : ℝ) ^ k * c1RenormProd δ σ_maj k := by
  have hσ0_meas2 : Measurable (Function.uncurry fun _ : Euc ↦ σ0) := hσ0_meas.comp measurable_snd
  have hv_nn : ∀ y ∈ Metric.ball (0 : Euc) 1,
      0 ≤ preciseRepresentative volume (W1p.value v) y :=
    preciseRepresentative_nonneg_of_ae_nonneg hσ0_meas2 (fun _ t ↦ hσ0_bdd t) hv_min
      (hv_range.mono fun _ h ↦ h.1)
  intro k
  induction k with
  | zero =>
    intro y hy
    rw [pow_zero, c1RenormProd_zero, mul_one]
    rw [pow_zero] at hy
    exact preciseRepresentative_le_of_ae_le hσ0_meas2 (fun _ t ↦ hσ0_bdd t) hv_min
      (hv_range.mono fun _ h ↦ h.2) y hy
  | succ k ih =>
    let a : ℝ := c1RenormProd δ σ_maj k
    have ha_pos : 0 < a := c1RenormProd_pos hσ_maj hσ_maj1 k
    have ha_le : a ≤ 1 := c1RenormProd_le_one hσ_maj hσ_maj1 k
    let r : ℝ := (2⁻¹ : ℝ) ^ k
    have hr_pos : 0 < r := pow_pos (by norm_num) k
    have hr_le : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    let b : ℝ := r * a
    have hb_pos : 0 < b := mul_pos hr_pos ha_pos
    have hb_le : b ≤ 1 := (mul_le_of_le_one_left ha_pos.le hr_le).trans ha_le
    have hball_r : ballOpen (0 : Euc) r ≤ ballOpen (0 : Euc) 1 := ballOpen_mono hr_le
    let vk := rescaleW1p (0 : Euc) hr_pos hb_pos (W1p.restrictL hball_r v)
    let σk : ℝ → ℝ := fun t ↦ (r / b) ^ 2 * σ0 (b * t)
    have hσk_meas : Measurable σk :=
      measurable_const.mul (hσ0_meas.comp (measurable_const.mul measurable_id))
    have hσk_bdd : ∀ t, |σk t| ≤ (r / b) ^ 2 * M0 := fun t ↦ by
      dsimp [σk]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hσ0_bdd _) (sq_nonneg _)
    have hvk_min : IsLocalEnergyMinimizer (fun _ ↦ σk) vk :=
      isLocalEnergyMinimizer_rescaleW1p_restrictL 0 hr_pos hb_pos hball_r hv_min
    have hvk_range : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Euc) 1),
        0 ≤ W1p.value vk y ∧ W1p.value vk y ≤ 1 := by
      have hres_ae : W1p.value (W1p.restrictL hball_r v) =ᵐ[volume.restrict (Metric.ball 0 r)]
          preciseRepresentative volume (W1p.value v) :=
        (W1p.value_restrictL_ae hball_r v).trans
          (ae_restrict_of_ae_restrict_of_subset hball_r (W1p.ae_eq_preciseRepresentative v))
      have hpull := ae_affineMap_open (0 : Euc) hr_pos (U := ballOpen (0 : Euc) 1)
        (V := ballOpen (0 : Euc) r) (mapsTo_affineMap_ball (0 : Euc) hr_pos) hres_ae
      filter_upwards [value_rescaleW1p_ae (0 : Euc) hr_pos hb_pos (W1p.restrictL hball_r v),
        hpull, ae_restrict_mem measurableSet_ball] with y h1 h2 hy
      rw [h1, h2]
      have hmap : (0 : Euc) + r • y ∈ Metric.ball (0 : Euc) r :=
        mapsTo_affineMap_ball (0 : Euc) hr_pos hy
      exact ⟨div_nonneg (hv_nn _ (hball_r hmap)) hb_pos.le,
        (div_le_one hb_pos).2 (ih _ hmap)⟩
    have hvk_zero : preciseRepresentative volume (W1p.value vk) 0 = 0 := by
      rw [preciseRepresentative_rescaleW1p_eq hσ0_meas2 (fun _ t ↦ hσ0_bdd t) hv_min
        (0 : Euc) hr_pos hb_pos hball_r (Metric.mem_ball_self one_pos),
        smul_zero, add_zero, hv_zero, zero_div]
    obtain ⟨hvk_clamp_min, hσk_clamp_meas, hσk_clamp_bdd_of⟩ :=
      isLocalEnergyMinimizer_clampUnit_autonomous hσk_meas hσk_bdd hvk_range hvk_min
    have hσk_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, |σk t - σk 0| ≤ δ := by
      intro t ht
      have hσk0 : σk 0 = 0 := by dsimp [σk]; rw [mul_zero, hσ0_zero, mul_zero]
      have hbt_Icc : b * t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hb_pos.le ht.1, (mul_le_of_le_one_left ht.1 hb_le).trans ht.2⟩
      have hrb : r / b = a⁻¹ := by dsimp [b]; field_simp [hr_pos.ne', ha_pos.ne']
      have hdom := hσ0_dom (b * t) hbt_Icc
      have hσk_nn : 0 ≤ σk t := mul_nonneg (sq_nonneg _) hdom.1
      rw [hσk0, sub_zero, abs_of_nonneg hσk_nn]
      have hbt_le : b * t ≤ a * r := by
        calc b * t ≤ b * 1 := mul_le_mul_of_nonneg_left ht.2 hb_pos.le
          _ = a * r := by dsimp [b]; ring
      calc σk t = a⁻¹ ^ 2 * σ0 (b * t) := by dsimp [σk]; rw [hrb]
        _ ≤ a⁻¹ ^ 2 * σ_maj (b * t) := mul_le_mul_of_nonneg_left hdom.2 (sq_nonneg _)
        _ ≤ a⁻¹ ^ 2 * σ_maj (a * r) :=
            mul_le_mul_of_nonneg_left (hσ_maj.le_of_le hbt_Icc.1 hbt_le) (sq_nonneg _)
        _ ≤ δ := c1RenormProd_smallness hσ_maj hσ_maj1 k
    have hvk_half :=
      hflat hσk_clamp_meas (hσk_clamp_bdd_of hσk_Icc) hvk_clamp_min hvk_range hvk_zero
    intro y hy
    let z : Euc := r⁻¹ • y
    have hz_norm : ‖z‖ < 1 / 2 := by
      rw [Metric.mem_ball, dist_zero_right] at hy
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
      calc r⁻¹ * ‖y‖ < r⁻¹ * ((2⁻¹ : ℝ) ^ (k + 1)) :=
            mul_lt_mul_of_pos_left hy (inv_pos.2 hr_pos)
        _ = 1 / 2 := by
            dsimp [r]
            rw [pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k (by norm_num)), one_mul]
            norm_num
    have hz_closed : z ∈ Metric.closedBall (0 : Euc) (1 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hz_norm.le
    have hz_ball1 : z ∈ Metric.ball (0 : Euc) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hscale_z : (0 : Euc) + r • z = y := by
      rw [zero_add, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hrep_z :
        preciseRepresentative volume (W1p.value vk) z =
          preciseRepresentative volume (W1p.value v) y / b :=
      (preciseRepresentative_rescaleW1p_eq hσ0_meas2 (fun _ t ↦ hσ0_bdd t) hv_min
        (0 : Euc) hr_pos hb_pos hball_r hz_ball1).trans (by rw [hscale_z])
    have hle_q : preciseRepresentative volume (W1p.value v) y / b ≤ 1 / 4 := by
      rw [← hrep_z]; exact hvk_half z hz_closed
    have hfac := (c1RenormFactors_mem_Icc hσ_maj hσ_maj1 k).1
    calc preciseRepresentative volume (W1p.value v) y
        ≤ (1 / 4 : ℝ) * b := (div_le_iff₀ hb_pos).1 hle_q
      _ = (2⁻¹ : ℝ) ^ (k + 1) * (a * (1 / 2 : ℝ)) := by dsimp [b, r]; rw [pow_succ]; ring
      _ ≤ (2⁻¹ : ℝ) ^ (k + 1) * (a * c1RenormFactors δ σ_maj k) := by gcongr
      _ = (2⁻¹ : ℝ) ^ (k + 1) * c1RenormProd δ σ_maj (k + 1) := by
          dsimp [a]; rw [c1RenormProd_succ]

private lemma pointwise_c1_bound_of_dyadic {δ : ℝ} {σ_maj : ℝ → ℝ}
    (hσ_maj : IsModulusOfContinuity σ_maj) (hσ_maj1 : σ_maj 1 ≤ δ)
    {vRep : Euc → ℝ} (hv0 : vRep 0 = 0)
    (hdyadic : ∀ k : ℕ, ∀ y ∈ Metric.ball (0 : Euc) ((2⁻¹ : ℝ) ^ k),
      vRep y ≤ (2⁻¹ : ℝ) ^ k * c1RenormProd δ σ_maj k)
    {y : Euc} (hy : y ∈ Metric.ball (0 : Euc) 1) :
    vRep y ≤ 2 * ‖y‖ * c1Modulus δ σ_maj ‖y‖ := by
  by_cases hy0 : y = 0
  · simp [hy0, hv0]
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have hy_lt : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    obtain ⟨k, hk_le, hk_lt⟩ := exists_dyadic_le_lt (by norm_num : (2⁻¹ : ℝ) < 1) hy_pos hy_lt
    have hy_k : y ∈ Metric.ball (0 : Euc) ((2⁻¹ : ℝ) ^ k) := by
      simpa [Metric.mem_ball, dist_zero_right] using hk_lt
    have hpow_le : (2⁻¹ : ℝ) ^ k ≤ 2 * ‖y‖ := by
      have hpow_eq : (2⁻¹ : ℝ) ^ k = 2 * (2⁻¹ : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      linarith
    have hmod_ge : c1RenormProd δ σ_maj k ≤ c1Modulus δ σ_maj ‖y‖ := by
      rw [c1Modulus_def]
      exact le_dyadicModulus_of_pow_le (antitone_c1RenormProd hσ_maj hσ_maj1)
        (c1RenormProd_nonneg hσ_maj hσ_maj1) k hk_le
    calc vRep y ≤ (2⁻¹ : ℝ) ^ k * c1RenormProd δ σ_maj k := hdyadic k y hy_k
      _ ≤ (2 * ‖y‖) * c1Modulus δ σ_maj ‖y‖ :=
          mul_le_mul hpow_le hmod_ge (c1RenormProd_nonneg hσ_maj hσ_maj1 k) (by positivity)
      _ = 2 * ‖y‖ * c1Modulus δ σ_maj ‖y‖ := by ring

end C1Helpers

/-! ### 2. $C^1$ Regularity and Vanishing Derivative at the Free Boundary -/

section C1Main

variable (n : ℕ)
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

/-- **$C^1$ regularity at interior zero points** of nonnegative local energy minimizers with
continuous modulus-of-continuity potential `σ`: there exist a universal constant `C > 0`
(depending only on `n`) and a modulus of continuity `ω` (depending only on `n`, `M`, and `σ`)
such that for every nonnegative local energy minimizer `u ∈ W^{1,2}(B_1(0))` with `u ≤ M_u` a.e.
on `B_{3/4}(0)` and every `x₀ ∈ B_{1/2}(0)` with `uRep(x₀) = 0`,
`|uRep(x)| ≤ C (M_u + √M) ‖x - x₀‖ ω(‖x - x₀‖)` for all `x ∈ B_{1/4}(x₀)`. -/
theorem exists_c1_regularity_at_zero_point :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : ℝ → ℝ} {M : ℝ},
        Measurable σ →
        IsModulusOfContinuity σ →
        (∀ t, |σ t| ≤ M) →
        0 ≤ M →
        ∃ ω : ℝ → ℝ, IsModulusOfContinuity ω ∧
          ∀ {M_u : ℝ}, 0 ≤ M_u →
            ∀ {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
              IsLocalEnergyMinimizer (fun _ ↦ σ) u →
              (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
                0 ≤ W1p.value u x) →
              (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 4)),
                W1p.value u x ≤ M_u) →
              ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))},
                x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) →
                preciseRepresentative volume (W1p.value u) x₀ = 0 →
                ∀ x ∈ Metric.ball x₀ (1 / 4),
                  |preciseRepresentative volume (W1p.value u) x| ≤
                    C * (M_u + √M) * ‖x - x₀‖ * ω ‖x - x₀‖ := by
  obtain ⟨δ, hδ, hflat⟩ :=
    exists_delta_flatness_autonomous n (by norm_num : (0 : ℝ) < 1 / 4)
  let C : ℝ := 8 * max 1 (√(δ⁻¹))
  have hC : 0 < C := by
    have h1 : (1 : ℝ) ≤ max 1 (√(δ⁻¹)) := le_max_left _ _
    dsimp [C]; linarith
  refine ⟨C, hC, fun {σ M} hσ_meas hσ hσ_bdd hM ↦ ?_⟩
  rcases hM.eq_or_lt with rfl | hM_pos
  · refine ⟨0, isModulusOfContinuity_zero,
      fun {M_u} hMu {u} hu hu_nn _ {x₀} hx₀ hu_zero x hx ↦ ?_⟩
    have hσ0 : ∀ t, σ t = 0 := fun t ↦ abs_nonpos_iff.1 (hσ_bdd t)
    have hball34 : ballOpen x₀ (1 / 4) ≤ ballOpen (0 : Euc) (3 / 4) :=
      ballOpen_quarter_le_three_quarters hx₀
    have hx₀34 : x₀ ∈ Metric.ball (0 : Euc) (3 / 4) :=
      Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4) hx₀
    have hux0 : preciseRepresentative volume (W1p.value u) x = 0 :=
      eq_zero_on_ball_three_quarters_of_zero_potential hσ0 hu hu_nn hx₀34 hu_zero (hball34 hx)
    simp [hux0]
  · have hσ_bd_nn : ∀ t ≥ 0, σ t ≤ M := fun t _ ↦ (le_abs_self _).trans (hσ_bdd t)
    let σ_unif : ℝ → ℝ := c1UniformPotential δ M σ
    have hσ_unif : IsModulusOfContinuity σ_unif :=
      isModulusOfContinuity_c1UniformPotential hδ hM_pos hσ hσ_bd_nn
    have hσ_unif1 : σ_unif 1 ≤ δ := c1UniformPotential_one_le hδ hM_pos hσ_bd_nn
    let ω : ℝ → ℝ := fun ρ ↦ c1Modulus δ σ_unif (4 * ρ)
    have hω : IsModulusOfContinuity ω :=
      (isModulusOfContinuity_c1Modulus hδ hσ_unif hσ_unif1).comp
        (isModulusOfContinuity_id.const_mul (by norm_num : (0 : ℝ) ≤ 4))
    refine ⟨ω, hω, fun {M_u} hMu {u} hu hu_nn hu_le {x₀} hx₀ hu_zero x hx ↦ ?_⟩
    have hσ_meas2 : Measurable (Function.uncurry fun _ : Euc ↦ σ) := hσ_meas.comp measurable_snd
    have hball34 : ballOpen x₀ (1 / 4) ≤ ballOpen (0 : Euc) (3 / 4) :=
      ballOpen_quarter_le_three_quarters hx₀
    have hball1 : ballOpen x₀ (1 / 4) ≤ ballOpen (0 : Euc) 1 :=
      hball34.trans (ballOpen_mono (by norm_num))
    let K : ℝ := M_u + √(M / δ)
    have hK_pos : 0 < K := add_pos_of_nonneg_of_pos hMu (Real.sqrt_pos.2 (div_pos hM_pos hδ))
    have hK_ge : √(M / δ) ≤ K := by dsimp [K]; linarith
    have hK_le : K ≤ max 1 (√(δ⁻¹)) * (M_u + √M) := by
      dsimp [K]
      rw [div_eq_inv_mul, Real.sqrt_mul (inv_nonneg.2 hδ.le) M, mul_add]
      exact add_le_add (le_mul_of_one_le_left hMu (le_max_left _ _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg M))
    have hq : (0 : ℝ) < 1 / 4 := by norm_num
    let v := rescaleW1p x₀ hq hK_pos (W1p.restrictL hball1 u)
    let σ0 : ℝ → ℝ := fun t ↦ ((1 / 4 : ℝ) / K) ^ 2 * σ (K * t)
    have hσ0_meas : Measurable σ0 :=
      measurable_const.mul (hσ_meas.comp (measurable_const.mul measurable_id))
    have hσ0_bdd : ∀ t, |σ0 t| ≤ ((1 / 4 : ℝ) / K) ^ 2 * M := fun t ↦ by
      dsimp [σ0]; rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hσ_bdd _) (sq_nonneg _)
    have hσ0_zero : σ0 0 = 0 := by dsimp [σ0]; rw [mul_zero, hσ.map_zero, mul_zero]
    have hσ0_dom : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ σ0 t ∧ σ0 t ≤ σ_unif t := by
      intro t ht
      have hσKt_nn : 0 ≤ σ (K * t) := hσ.nonneg (mul_nonneg hK_pos.le ht.1)
      refine ⟨mul_nonneg (sq_nonneg _) hσKt_nn, ?_⟩
      calc σ0 t = (1 / 4 : ℝ) * ((2⁻¹ / K) ^ 2 * σ (K * t)) := by dsimp [σ0]; ring
        _ ≤ 1 * ((2⁻¹ / K) ^ 2 * σ (K * t)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (sq_nonneg _) hσKt_nn)
        _ = (2⁻¹ / K) ^ 2 * σ (K * t) := one_mul _
        _ ≤ σ_unif t := div_sq_mul_le_c1UniformPotential hδ hM_pos hσ_bd_nn hK_ge ht.1
    have hv_min : IsLocalEnergyMinimizer (fun _ ↦ σ0) v :=
      isLocalEnergyMinimizer_rescaleW1p_restrictL x₀ hq hK_pos hball1 hu
    have hv_range : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Euc) 1),
        0 ≤ W1p.value v y ∧ W1p.value v y ≤ 1 := by
      have hu_on_q : ∀ᵐ z ∂volume.restrict (Metric.ball x₀ (1 / 4)),
          0 ≤ W1p.value (W1p.restrictL hball1 u) z ∧
            W1p.value (W1p.restrictL hball1 u) z ≤ M_u := by
        filter_upwards [W1p.value_restrictL_ae hball1 u,
          ae_restrict_of_ae_restrict_of_subset hball1 hu_nn,
          ae_restrict_of_ae_restrict_of_subset hball34 hu_le] with z h1 h2 h3
        rw [h1]; exact ⟨h2, h3⟩
      have hpull := ae_affineMap_open x₀ hq (U := ballOpen (0 : Euc) 1)
        (V := ballOpen x₀ (1 / 4)) (mapsTo_affineMap_ball x₀ hq) hu_on_q
      filter_upwards [value_rescaleW1p_ae x₀ hq hK_pos (W1p.restrictL hball1 u),
        hpull] with y h1 ⟨h2, h3⟩
      rw [h1]
      have hMu_le_K : M_u ≤ K := by dsimp [K]; linarith [Real.sqrt_nonneg (M / δ)]
      exact ⟨div_nonneg h2 hK_pos.le, (div_le_one hK_pos).2 (h3.trans hMu_le_K)⟩
    have hv_zero : preciseRepresentative volume (W1p.value v) 0 = 0 := by
      rw [preciseRepresentative_rescaleW1p_eq hσ_meas2 (fun _ t ↦ hσ_bdd t) hu x₀ hq hK_pos hball1
        (Metric.mem_ball_self one_pos), smul_zero, add_zero, hu_zero, zero_div]
    have hdyadic := dyadic_c1_bound_of_majorized_autonomous hflat hσ_unif hσ_unif1
      hσ0_meas hσ0_bdd hσ0_zero hσ0_dom hv_min hv_range hv_zero
    let y : Euc := (4 : ℝ) • (x - x₀)
    have hy_norm : ‖y‖ = 4 * ‖x - x₀‖ := by
      dsimp [y]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hy_ball : y ∈ Metric.ball (0 : Euc) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hy_norm]
      rw [Metric.mem_ball, dist_eq_norm] at hx
      linarith
    have hscale_y : x₀ + (1 / 4 : ℝ) • y = x := by dsimp [y]; rw [smul_smul]; norm_num
    have hrep_y :
        preciseRepresentative volume (W1p.value v) y =
          preciseRepresentative volume (W1p.value u) x / K :=
      (preciseRepresentative_rescaleW1p_eq hσ_meas2 (fun _ t ↦ hσ_bdd t) hu
        x₀ hq hK_pos hball1 hy_ball).trans (by rw [hscale_y])
    have hv_pt := pointwise_c1_bound_of_dyadic hσ_unif hσ_unif1 hv_zero hdyadic hy_ball
    rw [hrep_y, hy_norm] at hv_pt
    have hu_x_le : preciseRepresentative volume (W1p.value u) x ≤
        8 * K * ‖x - x₀‖ * ω ‖x - x₀‖ := by
      have h1 := (div_le_iff₀ hK_pos).1 hv_pt
      dsimp [ω]; linarith
    have hu_x_nn : 0 ≤ preciseRepresentative volume (W1p.value u) x :=
      preciseRepresentative_nonneg_of_ae_nonneg hσ_meas2 (fun _ t ↦ hσ_bdd t) hu hu_nn x
        (hball1 hx)
    have hω_nn : 0 ≤ ω ‖x - x₀‖ := hω.nonneg (norm_nonneg _)
    rw [abs_of_nonneg hu_x_nn]
    calc preciseRepresentative volume (W1p.value u) x
        ≤ 8 * K * ‖x - x₀‖ * ω ‖x - x₀‖ := hu_x_le
      _ ≤ 8 * (max 1 (√(δ⁻¹)) * (M_u + √M)) * ‖x - x₀‖ * ω ‖x - x₀‖ := by gcongr
      _ = C * (M_u + √M) * ‖x - x₀‖ * ω ‖x - x₀‖ := by dsimp [C]; ring

/-- **$C^1$ regularity at one-phase free-boundary points**: for any bounded measurable modulus of
continuity `σ` with `|σ| ≤ M`, there exist a universal constant `C > 0` (depending only on `n`)
and a modulus of continuity `ω` (depending only on `n`, `M`, and `σ`) such that for every
nonnegative local energy minimizer `u ∈ W^{1,2}(B_1(0))` with `u ≤ M_u` a.e. on `B_{3/4}(0)` and
every `x₀ ∈ ∂{u > 0} ∩ B_{1/2}(0)`,
`|uRep(x)| ≤ C (M_u + √M) ‖x - x₀‖ ω(‖x - x₀‖)` for all `x ∈ B_{1/4}(x₀)`. -/
theorem exists_c1_regularity_at_freeBoundary :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : ℝ → ℝ} {M : ℝ},
        Measurable σ →
        IsModulusOfContinuity σ →
        (∀ t, |σ t| ≤ M) →
        0 ≤ M →
        ∃ ω : ℝ → ℝ, IsModulusOfContinuity ω ∧
          ∀ {M_u : ℝ}, 0 ≤ M_u →
            ∀ {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
              IsLocalEnergyMinimizer (fun _ ↦ σ) u →
              (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
                0 ≤ W1p.value u x) →
              (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 4)),
                W1p.value u x ≤ M_u) →
              ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))},
                x₀ ∈ frontier {x | 0 < preciseRepresentative volume (W1p.value u) x} ∩
                  Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) →
                ∀ x ∈ Metric.ball x₀ (1 / 4),
                  |preciseRepresentative volume (W1p.value u) x| ≤
                    C * (M_u + √M) * ‖x - x₀‖ * ω ‖x - x₀‖ := by
  obtain ⟨C, hC, hc1⟩ := exists_c1_regularity_at_zero_point n
  refine ⟨C, hC, fun {σ M} hσ_meas hσ hσ_bdd hM ↦ ?_⟩
  obtain ⟨ω, hω, hbound⟩ := hc1 hσ_meas hσ hσ_bdd hM
  refine ⟨ω, hω, fun {M_u} hMu {u} hu hu_nn hu_le {x₀} hx₀ x hx ↦ ?_⟩
  have hσ_meas2 : Measurable (Function.uncurry fun _ : Euc ↦ σ) := hσ_meas.comp measurable_snd
  have hx₀_ball1 : x₀ ∈ (ballOpen (0 : Euc) 1 : Set Euc) :=
    Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hx₀.2
  have hu_zero : preciseRepresentative volume (W1p.value u) x₀ = 0 :=
    preciseRepresentative_eq_zero_of_mem_frontier_pos
      hσ_meas2 (fun _ t ↦ hσ_bdd t) hu hu_nn hx₀_ball1 hx₀.1
  exact hbound hMu hu hu_nn hu_le hx₀.2 hu_zero x hx

/-- Vanishing Fréchet derivative at every interior zero point of a nonnegative local energy
minimizer with continuous bounded modulus-of-continuity potential `σ`. -/
theorem hasFDerivAt_zero_of_c1_regularity_at_zero_point
    {σ : ℝ → ℝ} {M M_u : ℝ}
    (hσ_meas : Measurable σ) (hσ : IsModulusOfContinuity σ) (hσ_bdd : ∀ t, |σ t| ≤ M)
    (hM : 0 ≤ M) (hMu : 0 ≤ M_u)
    {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2}
    (hu : IsLocalEnergyMinimizer (fun _ ↦ σ) u)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      0 ≤ W1p.value u x)
    (hu_le : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 4)),
      W1p.value u x ≤ M_u)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hx₀ : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2))
    (hu_zero : preciseRepresentative volume (W1p.value u) x₀ = 0) :
    HasFDerivAt (preciseRepresentative volume (W1p.value u))
      (0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) x₀ := by
  obtain ⟨C, hC, hc1⟩ := exists_c1_regularity_at_zero_point n
  obtain ⟨ω, hω, hbound⟩ := hc1 hσ_meas hσ hσ_bdd hM
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let A : ℝ := C * (M_u + √M)
  have hA : 0 ≤ A := mul_nonneg hC.le (add_nonneg hMu (Real.sqrt_nonneg M))
  have hω_lim : Tendsto (fun x : Euc ↦ ω ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
    have hnorm : Tendsto (fun x : Euc ↦ ‖x - x₀‖) (𝓝 x₀) (𝓝[≥] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have hcont : Continuous (fun x : Euc ↦ ‖x - x₀‖) := by fun_prop
          simpa [sub_self] using (hcont.continuousAt (x := x₀)).tendsto)
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    exact hω.tendsto_zero.comp hnorm
  have hω_small : ∀ᶠ x in 𝓝 x₀, ω ‖x - x₀‖ < c / (A + 1) :=
    hω_lim.eventually (gt_mem_nhds (div_pos hc (by linarith)))
  filter_upwards [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 4), hω_small] with x hx hωx
  rw [hu_zero, sub_zero, zero_apply, sub_zero, Real.norm_eq_abs]
  calc |preciseRepresentative volume (W1p.value u) x|
      ≤ A * ‖x - x₀‖ * ω ‖x - x₀‖ := hbound hMu hu hu_nn hu_le hx₀ hu_zero x hx
    _ ≤ A * ‖x - x₀‖ * (c / (A + 1)) :=
        mul_le_mul_of_nonneg_left hωx.le (mul_nonneg hA (norm_nonneg _))
    _ = (A / (A + 1)) * (c * ‖x - x₀‖) := by ring
    _ ≤ 1 * (c * ‖x - x₀‖) :=
        mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).2 (by linarith))
          (mul_nonneg hc.le (norm_nonneg _))
    _ = c * ‖x - x₀‖ := one_mul _

/-- Vanishing Fréchet derivative (`∇ uRep(x₀) = 0`) at every one-phase free-boundary point
`x₀ ∈ ∂{u > 0} ∩ B_{1/2}(0)` of a nonnegative local energy minimizer with continuous bounded
modulus-of-continuity potential `σ`. -/
theorem hasFDerivAt_zero_of_c1_regularity_at_freeBoundary
    {σ : ℝ → ℝ} {M M_u : ℝ}
    (hσ_meas : Measurable σ) (hσ : IsModulusOfContinuity σ) (hσ_bdd : ∀ t, |σ t| ≤ M)
    (hM : 0 ≤ M) (hMu : 0 ≤ M_u)
    {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2}
    (hu : IsLocalEnergyMinimizer (fun _ ↦ σ) u)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      0 ≤ W1p.value u x)
    (hu_le : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 4)),
      W1p.value u x ≤ M_u)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hx₀ : x₀ ∈ frontier {x | 0 < preciseRepresentative volume (W1p.value u) x} ∩
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)) :
    HasFDerivAt (preciseRepresentative volume (W1p.value u))
      (0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) x₀ := by
  have hσ_meas2 : Measurable (Function.uncurry fun _ : Euc ↦ σ) := hσ_meas.comp measurable_snd
  have hx₀_ball1 : x₀ ∈ (ballOpen (0 : Euc) 1 : Set Euc) :=
    Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hx₀.2
  have hu_zero : preciseRepresentative volume (W1p.value u) x₀ = 0 :=
    preciseRepresentative_eq_zero_of_mem_frontier_pos
      hσ_meas2 (fun _ t ↦ hσ_bdd t) hu hu_nn hx₀_ball1 hx₀.1
  exact hasFDerivAt_zero_of_c1_regularity_at_zero_point n hσ_meas hσ hσ_bdd hM hMu hu hu_nn hu_le
    hx₀.2 hu_zero

/-! ### 3. Alt–Phillips Hölder Growth Specialization -/

/-- **Alt–Phillips $C^{1, \gamma / (2 - \gamma)}$ free-boundary growth**: for the universal
flatness threshold `δ > 0` (at flatness `1 / 4`), any `0 < γ ≤ 1`, and any normalized nonnegative
local energy minimizer `u ∈ W^{1,2}(B_1(0))` (`0 ≤ u ≤ 1` a.e., `uRep(0) = 0`) of a measurable
bounded potential agreeing with `δ t ^ γ` on `[0, 1]`, the renormalization factors stabilize at
`(2⁻¹) ^ (γ / (2 - γ))` and yield `|uRep(x)| ≤ 4 ‖x‖ ^ (2 / (2 - γ))` for all `x ∈ B_1(0)`. -/
theorem exists_c1_holder_growth_at_freeBoundary :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ 1 →
        ∀ {σ : ℝ → ℝ} {M : ℝ},
          Measurable σ →
          (∀ t, |σ t| ≤ M) →
          (∀ t ∈ Set.Icc (0 : ℝ) 1, σ t = δ * t ^ γ) →
          ∀ {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
            IsLocalEnergyMinimizer (fun _ ↦ σ) u →
            (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
              0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1) →
            preciseRepresentative volume (W1p.value u) 0 = 0 →
            ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
              |preciseRepresentative volume (W1p.value u) x| ≤ 4 * ‖x‖ ^ (2 / (2 - γ)) := by
  obtain ⟨δ, hδ, hflat⟩ :=
    exists_delta_flatness_autonomous n (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨δ, hδ, fun {γ} hγ0 hγ1 {σ M} hσ_meas hσ_bdd hσ_eq {u} hu hu_range hu_zero x hx ↦ ?_⟩
  let σ_maj : ℝ → ℝ := fun t ↦ δ * t ^ γ
  have hσ_maj : IsModulusOfContinuity σ_maj := isModulusOfContinuity_mul_rpow hδ.le hγ0
  have hσ_maj1 : σ_maj 1 ≤ δ := by simp [σ_maj]
  have hσ_zero : σ 0 = 0 := by
    rw [hσ_eq 0 ⟨le_rfl, zero_le_one⟩, Real.zero_rpow hγ0.ne', mul_zero]
  have hσ_dom : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ σ t ∧ σ t ≤ σ_maj t := fun t ht ↦ by
    rw [hσ_eq t ht]
    exact ⟨mul_nonneg hδ.le (Real.rpow_nonneg ht.1 γ), le_rfl⟩
  have hdyadic := dyadic_c1_bound_of_majorized_autonomous hflat hσ_maj hσ_maj1
    hσ_meas hσ_bdd hσ_zero hσ_dom hu hu_range hu_zero
  have hσ_meas2 : Measurable (Function.uncurry fun _ : Euc ↦ σ) := hσ_meas.comp measurable_snd
  have hu_nn : 0 ≤ preciseRepresentative volume (W1p.value u) x :=
    preciseRepresentative_nonneg_of_ae_nonneg hσ_meas2 (fun _ t ↦ hσ_bdd t) hu
      (hu_range.mono fun _ h ↦ h.1) x hx
  rw [abs_of_nonneg hu_nn]
  have h2mg : 0 < 2 - γ := by linarith
  have hexp_pos : 0 < 2 / (2 - γ) := div_pos (by norm_num) h2mg
  have hexp_le : 2 / (2 - γ) ≤ 2 := by
    rw [div_le_iff₀ h2mg]; linarith
  by_cases hx0 : x = 0
  · simp [hx0, hu_zero, Real.zero_rpow hexp_pos.ne']
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hx_lt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    obtain ⟨k, hk_le, hk_lt⟩ := exists_dyadic_le_lt (by norm_num : (2⁻¹ : ℝ) < 1) hx_pos hx_lt
    have hx_k : x ∈ Metric.ball (0 : Euc) ((2⁻¹ : ℝ) ^ k) := by
      simpa [Metric.mem_ball, dist_zero_right] using hk_lt
    have hpow_le : (2⁻¹ : ℝ) ^ k ≤ 2 * ‖x‖ := by
      have hpow_eq : (2⁻¹ : ℝ) ^ k = 2 * (2⁻¹ : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      linarith
    have h1_add : (1 : ℝ) + γ / (2 - γ) = 2 / (2 - γ) := by
      field_simp [h2mg.ne']; ring
    have hrk_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ k := pow_pos (by norm_num) k
    have htwo_pow_le : (2 : ℝ) ^ (2 / (2 - γ)) ≤ 4 := by
      calc (2 : ℝ) ^ (2 / (2 - γ)) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
        _ = 4 := by norm_num
    calc preciseRepresentative volume (W1p.value u) x
        ≤ (2⁻¹ : ℝ) ^ k * c1RenormProd δ σ_maj k := hdyadic k x hx_k
      _ = (2⁻¹ : ℝ) ^ k * ((2⁻¹ : ℝ) ^ k) ^ (γ / (2 - γ)) := by
          rw [c1RenormProd_rpow_eq hδ hγ0 hγ1 k]
      _ = ((2⁻¹ : ℝ) ^ k) ^ (1 : ℝ) * ((2⁻¹ : ℝ) ^ k) ^ (γ / (2 - γ)) := by
          rw [Real.rpow_one]
      _ = ((2⁻¹ : ℝ) ^ k) ^ (2 / (2 - γ)) := by
          rw [← Real.rpow_add hrk_pos, h1_add]
      _ ≤ (2 * ‖x‖) ^ (2 / (2 - γ)) :=
          Real.rpow_le_rpow hrk_pos.le hpow_le hexp_pos.le
      _ = (2 : ℝ) ^ (2 / (2 - γ)) * ‖x‖ ^ (2 / (2 - γ)) :=
          Real.mul_rpow (by norm_num) (norm_nonneg _)
      _ ≤ 4 * ‖x‖ ^ (2 / (2 - γ)) :=
          mul_le_mul_of_nonneg_right htwo_pow_le (Real.rpow_nonneg (norm_nonneg _) _)

/-! ### 4. Non-Vacuity Witness -/

/-- Non-vacuity witness for $C^1$ regularity at an interior zero point: the zero local energy
minimizer `u = 0` with zero potential at `x₀ = 0 ∈ B_{1/2}(0)` inhabits every hypothesis and
conclusion of `exists_c1_regularity_at_zero_point` and
`hasFDerivAt_zero_of_c1_regularity_at_zero_point`. -/
theorem exists_c1_regularity_witness_zero :
    ∃ C : ℝ, 0 < C ∧
      ∃ ω : ℝ → ℝ, IsModulusOfContinuity ω ∧
        let u0 : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2 := 0
        IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u0 ∧
        (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
          Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) ∧
        preciseRepresentative volume (W1p.value u0) 0 = 0 ∧
        HasFDerivAt (preciseRepresentative volume (W1p.value u0))
          (0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) 0 ∧
        ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4),
          |preciseRepresentative volume (W1p.value u0) x| ≤
            C * (0 + √(0 : ℝ)) * ‖x - 0‖ * ω ‖x - 0‖ := by
  obtain ⟨C, hC, hc1⟩ := exists_c1_regularity_at_zero_point n
  obtain ⟨ω, hω, hbound⟩ := hc1 (σ := 0) (M := 0) measurable_const isModulusOfContinuity_zero
    (fun _ ↦ by simp) le_rfl
  let u0 : W1p volume (ballOpen (0 : Euc) 1) 2 := 0
  have hval0 : (W1p.value u0 : Euc → ℝ) =ᵐ[volume.restrict (Metric.ball (0 : Euc) 1)] 0 := by
    have h0 : W1p.value u0 = 0 := by rw [← W1p.valueL_apply, map_zero]
    rw [h0]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (Metric.ball (0 : Euc) 1))
  have hnn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) 1), 0 ≤ W1p.value u0 x :=
    hval0.mono fun _ hx ↦ by rw [hx]; simp
  have hle : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) (3 / 4)), W1p.value u0 x ≤ 0 :=
    (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (by norm_num)) hval0).mono
      fun _ hx ↦ by rw [hx]; simp
  have hzero : preciseRepresentative volume (W1p.value u0) 0 = 0 :=
    abs_nonpos_iff.1 <| preciseRepresentative_abs_le_of_ae_abs_le (Omega := ballOpen (0 : Euc) 1)
      (σ := fun _ _ ↦ (0 : ℝ)) (M := 0) measurable_const (fun _ _ ↦ by simp)
      isLocalEnergyMinimizer_zero_zero (B := 0) (hval0.mono fun _ hy ↦ by rw [hy]; simp)
      0 (Metric.mem_ball_self one_pos)
  have hfderiv : HasFDerivAt (preciseRepresentative volume (W1p.value u0))
      (0 : Euc →L[ℝ] ℝ) 0 :=
    hasFDerivAt_zero_of_c1_regularity_at_zero_point n (σ := 0) (M := 0) (M_u := 0)
      measurable_const isModulusOfContinuity_zero (fun _ ↦ by simp) le_rfl le_rfl
      isLocalEnergyMinimizer_zero_zero hnn hle (Metric.mem_ball_self (by norm_num)) hzero
  exact ⟨C, hC, ω, hω, isLocalEnergyMinimizer_zero_zero, Metric.mem_ball_self (by norm_num),
    hzero, hfderiv,
    hbound le_rfl isLocalEnergyMinimizer_zero_zero hnn hle
      (Metric.mem_ball_self (by norm_num)) hzero⟩

end C1Main

end Papers.arxiv_2508_14736

end
