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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
public import Papers.arxiv_2508_14736.EnergySetup
public import Papers.arxiv_2508_14736.ModulusOfContinuity

import Mathlib.Analysis.Calculus.FDeriv.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.StrongMaximumPrinciple
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import Papers.arxiv_2508_14736.AffineScaling
import Papers.arxiv_2508_14736.C2Renormalization
import Papers.arxiv_2508_14736.FlatnessAndLipschitz
import Papers.arxiv_2508_14736.HarmonicReplacement
import Papers.arxiv_2508_14736.OnePhaseTruncation
import Papers.arxiv_2508_14736.TwoPhaseHolder
import Papers.arxiv_2508_14736.TwoPhaseHolderStep

/-!
# $C^2$ Regularity at the Free Boundary for $\mathrm{o}(t)$ Potentials

This module formalizes Section 5, Proposition 5.1 (`ASTU4-FINAL.tex`, lines 753–769) of *Borderline
regularity in singular free boundary problems* (`arXiv:2508.14736v1`), under standard Lean axioms.

When `u ∈ W^{1,2}(B_1(0))` is a nonnegative local energy minimizer of a measurable bounded modulus
of continuity `σ : ℝ → ℝ` satisfying `σ(t) = o(t)` as `t → 0⁺`, we establish a quadratic modulus
estimate `|uRep(x)| ≤ C * (M_u + √M) * ‖x - x₀‖ ^ 2 * ω(‖x - x₀‖)` on `B_{1/4}(x₀)` for every
free-boundary point `x₀ ∈ ∂{u > 0} ∩ B_{1/2}(0)`, where `C > 0` depends only on the dimension `n`
and `ω` is a modulus of continuity depending only on `n`, `M`, and `σ`. In particular, `uRep` has
vanishing Fréchet derivative and is `o(‖x - x₀‖ ^ 2)` at `x₀`.

## Main declarations (in `namespace Papers.«arxiv-2508.14736»`)

* `Papers.«arxiv-2508.14736».exists_c2_regularity_at_zero_point`: quadratic modulus decay at any
  interior zero point `x₀ ∈ B_{1/2}(0)` of a nonnegative local minimizer bounded by `M_u` a.e. on
  `B_{3/4}(0)`.
* `Papers.«arxiv-2508.14736».exists_c2_regularity_at_freeBoundary_ball_three_quarters`: quadratic
  modulus decay at one-phase free-boundary points `x₀ ∈ ∂{u > 0} ∩ B_{1/2}(0)` under the `B_{3/4}`
  upper bound.
* `Papers.«arxiv-2508.14736».exists_c2_regularity_at_freeBoundary`: Proposition 5.1 under the
  unit-ball upper bound `u ≤ M_u` a.e. on `B_1(0)`.
* `Papers.«arxiv-2508.14736».hasFDerivAt_zero_and_isLittleO_sq_at_freeBoundary`: vanishing Fréchet
  derivative and `o(‖x - x₀‖ ^ 2)` asymptotic decay at every free-boundary point
  `x₀ ∈ ∂{u > 0} ∩ B_{1/2}(0)`.
* `Papers.«arxiv-2508.14736».exists_c2_regularity_witness_zero`,
  `Papers.«arxiv-2508.14736».exists_c2_regularity_witness_sq`: non-vacuity witnesses on
  `W^{1,2}(B_1(0))` for both `M = 0` and `M > 0`.

## Source correspondence

Corresponds to Section 5 of `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`):
* Proposition 5.1 (lines 755–769): `exists_c2_regularity_at_zero_point`,
  `exists_c2_regularity_at_freeBoundary_ball_three_quarters`,
  `exists_c2_regularity_at_freeBoundary`, `hasFDerivAt_zero_and_isLittleO_sq_at_freeBoundary`.

## Formalization notes

* In `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`, Section 5, Proposition 5.1, lines 755–769), two
  refinements from the upstream modules are incorporated:
  1. Rescaling on `B_{1/4}(x₀) ⊆ B_{3/4}(0)` rather than `B_{1/2}(x₀)` keeps the rescaled domain
     inside `B_{3/4}(0)` for all `x₀ ∈ B_{1/2}(0)`.
  2. Replacing `f(t) = t^{-2} 2^2 σ(2^{-2} t)` by the monotone-ratio uniform slope majorant
     `c2SlopeModulus` and zooming to a dyadic scale `r₀ = 2⁻¹ ^ k₀` where
     `c2SlopeModulus δ M σ r₀ ≤ δ` ensures step-`k` potential smallness across the entire
     renormalization iteration (`C2Renormalization`), yielding a continuous modulus `ω`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Asymptotics Filter InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.MeasureTheory
  TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Topology

/-! ### 1. Zero-Potential Vanishing and Rescaling Helpers -/

section Helpers

variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

private lemma ballOpen_quarter_le_ballOpen_three_quarters {x₀ : Euc}
    (hx₀ : x₀ ∈ Metric.ball (0 : Euc) (1 / 2)) :
    ballOpen x₀ (1 / 4) ≤ ballOpen (0 : Euc) (3 / 4) := by
  intro y hy
  simp only [Metric.mem_ball] at hx₀ hy ⊢
  calc dist y 0 ≤ dist y x₀ + dist x₀ 0 := dist_triangle y x₀ 0
    _ < 1 / 4 + 1 / 2 := add_lt_add hy hx₀
    _ = 3 / 4 := by norm_num

private lemma eqOn_open_of_continuousOn_of_ae_eq {U : Set Euc} (hU : IsOpen U)
    {f g : Euc → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (heq : f =ᵐ[volume.restrict U] g) :
    ∀ x ∈ U, f x = g x := by
  let V : Set Euc := U ∩ (fun y ↦ f y - g y) ⁻¹' ({(0 : ℝ)}ᶜ)
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact Filter.inter_mem (hU.mem_nhds hx.1)
      (((hf.sub hg).continuousAt (hU.mem_nhds hx.1)).preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hx.2))
  have hV_null : volume V = 0 := by
    have hres : volume.restrict U V = volume V := by
      rw [Measure.restrict_apply hV_open.measurableSet,
        Set.inter_eq_self_of_subset_left Set.inter_subset_left]
    rw [← hres]
    exact measure_mono_null (fun _ hy ↦ sub_ne_zero.1 hy.2) (ae_iff.1 heq)
  have hV_empty : V = ∅ := (hV_open.measure_eq_zero_iff volume).1 hV_null
  intro x hx
  by_contra hne
  have hxV : x ∈ V := ⟨hx, sub_ne_zero.2 hne⟩
  rw [hV_empty] at hxV
  exact hxV

private lemma preciseRepresentative_eq_zero_on_ball_three_quarters_of_zero_potential
    {u : W1p volume (ballOpen (0 : Euc) 1) 2}
    (hu : IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) 1), 0 ≤ W1p.value u x)
    {x₀ : Euc} (hx₀ : x₀ ∈ Metric.ball (0 : Euc) (3 / 4))
    (hu_zero : preciseRepresentative volume (W1p.value u) x₀ = 0) :
    ∀ x ∈ Metric.ball (0 : Euc) (3 / 4),
      preciseRepresentative volume (W1p.value u) x = 0 := by
  let B34 : Opens Euc := ballOpen (0 : Euc) (3 / 4)
  have hB34 : B34 ≤ ballOpen (0 : Euc) 1 := ballOpen_mono (by norm_num)
  let u34 : W1p volume B34 2 := W1p.restrictL hB34 u
  have hu34_min : IsEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u34 :=
    (isLocalEnergyMinimizer_iff _ _).1 hu B34 hB34
  obtain ⟨h, hh⟩ := exists_isHarmonicReplacement_of_subset_ball (Omega := B34)
    (z := (0 : Euc)) (R := 3 / 4) subset_rfl u34
  have hsub_mem : h - u34 ∈ w1p0Submodule volume B34 2 := by
    have hneg := (ClosedSubmodule.mem_toSubmodule_iff _ _).1
      ((w1p0Submodule volume B34 2).neg_mem
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).2 hh.sub_mem_w1p0Submodule))
    simpa [neg_sub] using hneg
  have hmin := (isEnergyMinimizer_iff _ _).1 hu34_min h hsub_mem
  rw [dirichletPotentialEnergy_zero_potential, dirichletPotentialEnergy_zero_potential] at hmin
  have hpyth := hh.setIntegral_norm_gradient_sub_sq_eq
  have hgrad_int_le :
      ∫ x in (B34 : Set Euc), ‖W1p.gradient (u34 - h) x‖ ^ 2 ≤ 0 := by
    have hsub_eq : ∫ x in (B34 : Set Euc), ‖W1p.gradient (u34 - h) x‖ ^ 2 =
        ∫ x in (B34 : Set Euc), ‖W1p.gradient u34 x - W1p.gradient h x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (W1p.gradient u34) (W1p.gradient h)] with y hy
      rw [W1p.gradient_sub, hy, Pi.sub_apply]
    rw [hsub_eq, hpyth]
    linarith
  have hgrad_sq_eq : ‖W1p.gradient (u34 - h)‖ ^ 2 =
      ∫ x in (B34 : Set Euc), ‖W1p.gradient (u34 - h) x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    exact real_inner_self_eq_norm_sq _
  have hgrad0 : W1p.gradient (u34 - h) = 0 := by
    have hsq0 : ‖W1p.gradient (u34 - h)‖ ^ 2 = 0 :=
      le_antisymm (hgrad_sq_eq ▸ hgrad_int_le) (sq_nonneg _)
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq0)
  have hval0 : W1p.value (u34 - h) = 0 := by
    have hle := W1p.norm_value_le_mul_norm_gradient_of_subset_ball
      (c := (0 : Euc)) (R := 3 / 4) subset_rfl hh.sub_mem_w1p0Submodule
    rw [hgrad0, norm_zero, mul_zero] at hle
    exact norm_eq_zero.1 (le_antisymm hle (norm_nonneg _))
  have hu34_eq_h : u34 = h := by
    refine sub_eq_zero.1 (W1p.ext ?_ ?_)
    · rw [hval0, ← W1p.valueL_apply, map_zero]
    · rw [hgrad0, ← W1p.gradientL_apply, map_zero]
  obtain ⟨hRep, hhRep_harm, hhRep_ae⟩ := hh.exists_harmonicOnNhd_ae_eq
  have huRep_cont : ContinuousOn (preciseRepresentative volume (W1p.value u))
      (Metric.ball (0 : Euc) (3 / 4)) :=
    (continuousOn_preciseRepresentative_of_isLocalEnergyMinimizer
      (σ := fun _ _ ↦ (0 : ℝ)) (M := 0) measurable_const (fun _ _ ↦ by simp) hu).mono
      (Metric.ball_subset_ball (by norm_num))
  have hhRep_cont : ContinuousOn hRep (Metric.ball (0 : Euc) (3 / 4)) :=
    fun y hy ↦ (hhRep_harm y hy).1.continuousAt.continuousWithinAt
  have hae_rep : preciseRepresentative volume (W1p.value u) =ᵐ[
      volume.restrict (Metric.ball (0 : Euc) (3 / 4))] hRep := by
    have hu_res := W1p.value_restrictL_ae hB34 u
    have hu_pr := ae_restrict_of_ae_restrict_of_subset hB34 (W1p.ae_eq_preciseRepresentative u)
    rw [← hu34_eq_h] at hhRep_ae
    filter_upwards [hu_pr, hu_res, hhRep_ae] with y h1 h2 h3
    rw [← h1, ← h2, h3]
  have heq_on : ∀ y ∈ Metric.ball (0 : Euc) (3 / 4),
      preciseRepresentative volume (W1p.value u) y = hRep y :=
    eqOn_open_of_continuousOn_of_ae_eq Metric.isOpen_ball huRep_cont hhRep_cont hae_rep
  have hhRep_nn : ∀ y ∈ Metric.ball (0 : Euc) (3 / 4), 0 ≤ hRep y := fun y hy ↦ by
    rw [← heq_on y hy]
    exact preciseRepresentative_nonneg_of_ae_nonneg (σ := fun _ _ ↦ (0 : ℝ)) (M := 0)
      measurable_const (fun _ _ ↦ by simp) hu hu_nn y
      (Metric.ball_subset_ball (by norm_num) hy)
  have hhRep_zero : hRep x₀ = 0 := by rw [← heq_on x₀ hx₀, hu_zero]
  have hhRep_eq_zero : EqOn hRep 0 (Metric.ball (0 : Euc) (3 / 4)) :=
    TauCeti.eq_zero_on_of_harmonicOnNhd_of_nonneg_of_eq_zero_of_isOpen
      Metric.isOpen_ball hx₀ (convex_ball (0 : Euc) (3 / 4)).isPreconnected
      hhRep_harm hhRep_nn hhRep_zero
  intro x hx
  rw [heq_on x hx, hhRep_eq_zero hx, Pi.zero_apply]

/-- Pre-zoom dyadic Lipschitz decay for a normalized local minimizer whose potential is nonnegative
and bounded by `δ` on `[0, 1]` and vanishes at `0`. -/
private lemma prezoom_dyadic_decay {δ : ℝ}
    (hflat : ∀ {σ : ℝ → ℝ},
      Measurable σ →
      (∀ t, |σ t| ≤ δ) →
      ∀ {u : W1p volume (ballOpen (0 : Euc) 1) 2},
        IsLocalEnergyMinimizer (fun _ ↦ σ) u →
        (∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) 1),
          0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1) →
        preciseRepresentative volume (W1p.value u) 0 = 0 →
        ∀ x ∈ Metric.closedBall (0 : Euc) (1 / 2),
          preciseRepresentative volume (W1p.value u) x ≤ 1 / 8)
    {σtilde : ℝ → ℝ} {Mtilde : ℝ}
    (hσ_meas : Measurable σtilde) (hσ_bdd : ∀ t, |σtilde t| ≤ Mtilde)
    (hσ0 : σtilde 0 = 0) (hσ_nn : ∀ t ≥ 0, 0 ≤ σtilde t) (hσ_small : ∀ t ≥ 0, σtilde t ≤ δ)
    {v : W1p volume (ballOpen (0 : Euc) 1) 2}
    (hv_min : IsLocalEnergyMinimizer (fun _ ↦ σtilde) v)
    (hv_range : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Euc) 1),
      0 ≤ W1p.value v y ∧ W1p.value v y ≤ 1)
    (hv_zero : preciseRepresentative volume (W1p.value v) 0 = 0) :
    ∀ j : ℕ, ∀ y : Euc, ‖y‖ < 1 → ‖y‖ ≤ (2⁻¹ : ℝ) ^ j →
      preciseRepresentative volume (W1p.value v) y ≤ (2⁻¹ : ℝ) ^ j := by
  have hσ_unc : Measurable (Function.uncurry fun _ : Euc ↦ σtilde) :=
    hσ_meas.comp measurable_snd
  have hv_nn : ∀ y ∈ Metric.ball (0 : Euc) 1,
      0 ≤ preciseRepresentative volume (W1p.value v) y :=
    preciseRepresentative_nonneg_of_ae_nonneg hσ_unc (fun _ t ↦ hσ_bdd t) hv_min
      (hv_range.mono fun _ h ↦ h.1)
  have hv_le1 : ∀ y ∈ Metric.ball (0 : Euc) 1,
      preciseRepresentative volume (W1p.value v) y ≤ 1 :=
    preciseRepresentative_le_of_ae_le hσ_unc (fun _ t ↦ hσ_bdd t) hv_min
      (hv_range.mono fun _ h ↦ h.2)
  intro j
  induction j with
  | zero =>
    intro y hy_lt _
    rw [pow_zero]
    exact hv_le1 y (by simpa [Metric.mem_ball, dist_zero_right] using hy_lt)
  | succ j ih =>
    let r : ℝ := (2⁻¹ : ℝ) ^ j
    have hr_pos : 0 < r := pow_pos (by norm_num) j
    have hr_le1 : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hball_r : ballOpen (0 : Euc) r ≤ ballOpen (0 : Euc) 1 := ballOpen_mono hr_le1
    let w := rescaleW1p (0 : Euc) hr_pos hr_pos (W1p.restrictL hball_r v)
    let σj : ℝ → ℝ := fun t ↦ (r / r) ^ 2 * σtilde (r * t)
    have hσj_meas : Measurable σj :=
      measurable_const.mul (hσ_meas.comp (measurable_const.mul measurable_id))
    have hσj_bdd : ∀ t, |σj t| ≤ (r / r) ^ 2 * Mtilde := fun t ↦ by
      dsimp [σj]
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hσ_bdd _) (sq_nonneg _)
    have hw_min : IsLocalEnergyMinimizer (fun _ ↦ σj) w :=
      isLocalEnergyMinimizer_rescaleW1p_restrictL (0 : Euc) hr_pos hr_pos hball_r hv_min
    have hw_range : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : Euc) 1),
        0 ≤ W1p.value w z ∧ W1p.value w z ≤ 1 := by
      have hres_ae : W1p.value (W1p.restrictL hball_r v) =ᵐ[volume.restrict (Metric.ball 0 r)]
          preciseRepresentative volume (W1p.value v) :=
        (W1p.value_restrictL_ae hball_r v).trans
          (ae_restrict_of_ae_restrict_of_subset hball_r (W1p.ae_eq_preciseRepresentative v))
      have hpull := ae_affineMap_open (0 : Euc) hr_pos (U := ballOpen (0 : Euc) 1)
        (V := ballOpen (0 : Euc) r) (mapsTo_affineMap_ball (0 : Euc) hr_pos) hres_ae
      filter_upwards [value_rescaleW1p_ae (0 : Euc) hr_pos hr_pos (W1p.restrictL hball_r v),
        hpull, ae_restrict_mem measurableSet_ball] with z h1 h2 hz
      rw [h1, h2]
      have hmap : (0 : Euc) + r • z ∈ Metric.ball (0 : Euc) r :=
        mapsTo_affineMap_ball (0 : Euc) hr_pos hz
      have hnorm_lt : ‖(0 : Euc) + r • z‖ < r := by
        simpa [Metric.mem_ball, dist_zero_right] using hmap
      exact ⟨div_nonneg (hv_nn _ (hball_r hmap)) hr_pos.le,
        (div_le_one hr_pos).2 (ih _ (hnorm_lt.trans_le hr_le1) hnorm_lt.le)⟩
    have hw_zero : preciseRepresentative volume (W1p.value w) 0 = 0 := by
      rw [preciseRepresentative_rescaleW1p_eq hσ_unc (fun _ t ↦ hσ_bdd t) hv_min
        (0 : Euc) hr_pos hr_pos hball_r (Metric.mem_ball_self one_pos),
        smul_zero, add_zero, hv_zero, zero_div]
    obtain ⟨hw_clamp_min, hσc_meas, hσc_bdd_of⟩ :=
      isLocalEnergyMinimizer_clampUnit_autonomous hσj_meas hσj_bdd hw_range hw_min
    have hσj_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, |σj t - σj 0| ≤ δ := by
      intro t ht
      have h0 : σj 0 = 0 := by dsimp [σj]; rw [mul_zero, hσ0, mul_zero]
      have hval : σj t = σtilde (r * t) := by
        dsimp [σj]; rw [div_self hr_pos.ne', one_pow, one_mul]
      rw [h0, sub_zero, hval, abs_of_nonneg (hσ_nn _ (mul_nonneg hr_pos.le ht.1))]
      exact hσ_small _ (mul_nonneg hr_pos.le ht.1)
    have hw_half := hflat hσc_meas (hσc_bdd_of hσj_Icc) hw_clamp_min hw_range hw_zero
    intro y _ hy_le
    let z : Euc := r⁻¹ • y
    have hz_norm : ‖z‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
      calc r⁻¹ * ‖y‖ ≤ r⁻¹ * ((2⁻¹ : ℝ) ^ (j + 1)) :=
            mul_le_mul_of_nonneg_left hy_le (inv_nonneg.2 hr_pos.le)
        _ = 1 / 2 := by
            dsimp [r]
            rw [pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero j (by norm_num)), one_mul]
            norm_num
    have hz_closed : z ∈ Metric.closedBall (0 : Euc) (1 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hz_norm
    have hz_ball1 : z ∈ Metric.ball (0 : Euc) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hscale_z : (0 : Euc) + r • z = y := by
      rw [zero_add, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hrep_z :
        preciseRepresentative volume (W1p.value w) z =
          preciseRepresentative volume (W1p.value v) y / r :=
      (preciseRepresentative_rescaleW1p_eq hσ_unc (fun _ t ↦ hσ_bdd t) hv_min
        (0 : Euc) hr_pos hr_pos hball_r hz_ball1).trans (by rw [hscale_z])
    have hle_half : preciseRepresentative volume (W1p.value v) y / r ≤ 1 / 2 := by
      rw [← hrep_z]
      exact (hw_half z hz_closed).trans (by norm_num)
    calc preciseRepresentative volume (W1p.value v) y
        ≤ (1 / 2 : ℝ) * r := (div_le_iff₀ hr_pos).1 hle_half
      _ = (2⁻¹ : ℝ) ^ (j + 1) := by dsimp [r]; rw [pow_succ]; ring

/-- Zoomed $C^2$ renormalization induction at scale `r₀ = (2⁻¹) ^ k₀`: for every `k : ℕ`,
`vRep y ≤ (2⁻¹)^k₀ * (2⁻¹)^(2*k) * c2RenormProd δ m k₀ k` on `‖y‖ ≤ (2⁻¹)^(k₀ + k)` inside
`B_1(0)`. -/
private lemma c2_renorm_dyadic_decay {δ : ℝ} {m : ℝ → ℝ}
    (hm : IsModulusOfContinuity m) {k₀ : ℕ} (hm_le : m ((2⁻¹ : ℝ) ^ k₀) ≤ δ)
    (hflat : ∀ {σ : ℝ → ℝ},
      Measurable σ →
      (∀ t, |σ t| ≤ δ) →
      ∀ {u : W1p volume (ballOpen (0 : Euc) 1) 2},
        IsLocalEnergyMinimizer (fun _ ↦ σ) u →
        (∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) 1),
          0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1) →
        preciseRepresentative volume (W1p.value u) 0 = 0 →
        ∀ x ∈ Metric.closedBall (0 : Euc) (1 / 2),
          preciseRepresentative volume (W1p.value u) x ≤ 1 / 8)
    {σtilde : ℝ → ℝ} {Mtilde : ℝ}
    (hσ_meas : Measurable σtilde) (hσ_bdd : ∀ t, |σtilde t| ≤ Mtilde)
    (hσ0 : σtilde 0 = 0) (hσ_nn : ∀ t ≥ 0, 0 ≤ σtilde t)
    (hσ_slope : ∀ t ≥ 0, σtilde t ≤ t * m t)
    {v : W1p volume (ballOpen (0 : Euc) 1) 2}
    (hv_min : IsLocalEnergyMinimizer (fun _ ↦ σtilde) v)
    (hv_range : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Euc) 1),
      0 ≤ W1p.value v y ∧ W1p.value v y ≤ 1)
    (hv_zero : preciseRepresentative volume (W1p.value v) 0 = 0)
    (hbase : ∀ y : Euc, ‖y‖ < 1 → ‖y‖ ≤ (2⁻¹ : ℝ) ^ k₀ →
      preciseRepresentative volume (W1p.value v) y ≤ (2⁻¹ : ℝ) ^ k₀) :
    ∀ k : ℕ, ∀ y : Euc, ‖y‖ < 1 → ‖y‖ ≤ (2⁻¹ : ℝ) ^ (k₀ + k) →
      preciseRepresentative volume (W1p.value v) y ≤
        (2⁻¹ : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ (2 * k) * c2RenormProd δ m k₀ k := by
  have hσ_unc : Measurable (Function.uncurry fun _ : Euc ↦ σtilde) :=
    hσ_meas.comp measurable_snd
  have hv_nn : ∀ y ∈ Metric.ball (0 : Euc) 1,
      0 ≤ preciseRepresentative volume (W1p.value v) y :=
    preciseRepresentative_nonneg_of_ae_nonneg hσ_unc (fun _ t ↦ hσ_bdd t) hv_min
      (hv_range.mono fun _ h ↦ h.1)
  intro k
  induction k with
  | zero =>
    intro y hy_lt hy_le
    simpa [c2RenormProd_zero] using hbase y hy_lt (by simpa using hy_le)
  | succ k ih =>
    let ak : ℝ := c2RenormProd δ m k₀ k
    have hak_pos : 0 < ak := c2RenormProd_pos hm hm_le k
    let rk : ℝ := (2⁻¹ : ℝ) ^ (k₀ + k)
    have hrk_pos : 0 < rk := pow_pos (by norm_num) (k₀ + k)
    have hrk_le1 : rk ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    let bk : ℝ := (2⁻¹ : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ (2 * k) * ak
    have hbk_pos : 0 < bk := by positivity
    have hball_rk : ballOpen (0 : Euc) rk ≤ ballOpen (0 : Euc) 1 := ballOpen_mono hrk_le1
    let vk := rescaleW1p (0 : Euc) hrk_pos hbk_pos (W1p.restrictL hball_rk v)
    let σk : ℝ → ℝ := fun t ↦ (rk / bk) ^ 2 * σtilde (bk * t)
    have hσk_meas : Measurable σk :=
      measurable_const.mul (hσ_meas.comp (measurable_const.mul measurable_id))
    have hσk_bdd : ∀ t, |σk t| ≤ (rk / bk) ^ 2 * Mtilde := fun t ↦ by
      dsimp [σk]
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hσ_bdd _) (sq_nonneg _)
    have hvk_min : IsLocalEnergyMinimizer (fun _ ↦ σk) vk :=
      isLocalEnergyMinimizer_rescaleW1p_restrictL (0 : Euc) hrk_pos hbk_pos hball_rk hv_min
    have hvk_range : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : Euc) 1),
        0 ≤ W1p.value vk z ∧ W1p.value vk z ≤ 1 := by
      have hres_ae : W1p.value (W1p.restrictL hball_rk v) =ᵐ[volume.restrict (Metric.ball 0 rk)]
          preciseRepresentative volume (W1p.value v) :=
        (W1p.value_restrictL_ae hball_rk v).trans
          (ae_restrict_of_ae_restrict_of_subset hball_rk (W1p.ae_eq_preciseRepresentative v))
      have hpull := ae_affineMap_open (0 : Euc) hrk_pos (U := ballOpen (0 : Euc) 1)
        (V := ballOpen (0 : Euc) rk) (mapsTo_affineMap_ball (0 : Euc) hrk_pos) hres_ae
      filter_upwards [value_rescaleW1p_ae (0 : Euc) hrk_pos hbk_pos (W1p.restrictL hball_rk v),
        hpull, ae_restrict_mem measurableSet_ball] with z h1 h2 hz
      rw [h1, h2]
      have hmap : (0 : Euc) + rk • z ∈ Metric.ball (0 : Euc) rk :=
        mapsTo_affineMap_ball (0 : Euc) hrk_pos hz
      have hnorm_lt : ‖(0 : Euc) + rk • z‖ < rk := by
        simpa [Metric.mem_ball, dist_zero_right] using hmap
      exact ⟨div_nonneg (hv_nn _ (hball_rk hmap)) hbk_pos.le,
        (div_le_one hbk_pos).2 (ih _ (hnorm_lt.trans_le hrk_le1) hnorm_lt.le)⟩
    have hvk_zero : preciseRepresentative volume (W1p.value vk) 0 = 0 := by
      rw [preciseRepresentative_rescaleW1p_eq hσ_unc (fun _ t ↦ hσ_bdd t) hv_min
        (0 : Euc) hrk_pos hbk_pos hball_rk (Metric.mem_ball_self one_pos),
        smul_zero, add_zero, hv_zero, zero_div]
    have hratio : rk / bk = (2 : ℝ) ^ k / ak := by
      rw [div_eq_div_iff hbk_pos.ne' hak_pos.ne']
      dsimp [rk, bk]
      have h2k : (2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (2 * k) = (2⁻¹ : ℝ) ^ k := by
        rw [two_mul, pow_add, ← mul_assoc, ← mul_pow]; norm_num
      calc (2⁻¹ : ℝ) ^ (k₀ + k) * ak
          = (2⁻¹ : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ k * ak := by rw [pow_add]
        _ = (2⁻¹ : ℝ) ^ k₀ * ((2 : ℝ) ^ k * (2⁻¹ : ℝ) ^ (2 * k)) * ak := by rw [h2k]
        _ = (2 : ℝ) ^ k * ((2⁻¹ : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ (2 * k) * ak) := by ring
    obtain ⟨hvk_clamp_min, hσc_meas, hσc_bdd_of⟩ :=
      isLocalEnergyMinimizer_clampUnit_autonomous hσk_meas hσk_bdd hvk_range hvk_min
    have hσk_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, |σk t - σk 0| ≤ δ := by
      intro t ht
      have h0 : σk 0 = 0 := by dsimp [σk]; rw [mul_zero, hσ0, mul_zero]
      have hnn : 0 ≤ σk t :=
        mul_nonneg (sq_nonneg _) (hσ_nn _ (mul_nonneg hbk_pos.le ht.1))
      rw [h0, sub_zero, abs_of_nonneg hnn]
      have hbt_nn : 0 ≤ bk * t := mul_nonneg hbk_pos.le ht.1
      have hbt_le : bk * t ≤ bk := mul_le_of_le_one_right hbk_pos.le ht.2
      have hsmall := c2RenormProd_smallness hm hm_le k
      have hbk_eq1 : bk = (2⁻¹ : ℝ) ^ k₀ * (ak * (2⁻¹ : ℝ) ^ (2 * k)) := by dsimp [bk]; ring
      have hbk_eq2 : bk = (2⁻¹ : ℝ) ^ k₀ * ak * (2⁻¹ : ℝ) ^ (2 * k) := by dsimp [bk]; ring
      have hprod_le : (bk * t) * m (bk * t) ≤ bk * m bk :=
        mul_le_mul hbt_le (hm.le_of_le hbt_nn hbt_le) (hm.nonneg hbt_nn) hbk_pos.le
      calc σk t = ((2 : ℝ) ^ k / ak) ^ 2 * σtilde (bk * t) := by dsimp [σk]; rw [hratio]
        _ ≤ ((2 : ℝ) ^ k / ak) ^ 2 * ((bk * t) * m (bk * t)) :=
            mul_le_mul_of_nonneg_left (hσ_slope _ hbt_nn) (sq_nonneg _)
        _ ≤ ((2 : ℝ) ^ k / ak) ^ 2 * (bk * m bk) :=
            mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _)
        _ = ((2 : ℝ) ^ k / ak) ^ 2 *
              ((2⁻¹ : ℝ) ^ k₀ * (ak * (2⁻¹ : ℝ) ^ (2 * k)) *
                m ((2⁻¹ : ℝ) ^ k₀ * ak * (2⁻¹ : ℝ) ^ (2 * k))) := by
            congr 1
            exact congrArg₂ (· * ·) hbk_eq1 (congrArg m hbk_eq2)
        _ ≤ δ := hsmall
    have hvk_half := hflat hσc_meas (hσc_bdd_of hσk_Icc) hvk_clamp_min hvk_range hvk_zero
    intro y _ hy_le
    let z : Euc := rk⁻¹ • y
    have hz_norm : ‖z‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrk_pos.le)]
      calc rk⁻¹ * ‖y‖ ≤ rk⁻¹ * ((2⁻¹ : ℝ) ^ (k₀ + (k + 1))) :=
            mul_le_mul_of_nonneg_left hy_le (inv_nonneg.2 hrk_pos.le)
        _ = 1 / 2 := by
            dsimp [rk]
            rw [← add_assoc, pow_succ, ← mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero (k₀ + k) (by norm_num)), one_mul]
            norm_num
    have hz_closed : z ∈ Metric.closedBall (0 : Euc) (1 / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hz_norm
    have hz_ball1 : z ∈ Metric.ball (0 : Euc) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; linarith
    have hscale_z : (0 : Euc) + rk • z = y := by
      rw [zero_add, smul_smul, mul_inv_cancel₀ hrk_pos.ne', one_smul]
    have hrep_z :
        preciseRepresentative volume (W1p.value vk) z =
          preciseRepresentative volume (W1p.value v) y / bk :=
      (preciseRepresentative_rescaleW1p_eq hσ_unc (fun _ t ↦ hσ_bdd t) hv_min
        (0 : Euc) hrk_pos hbk_pos hball_rk hz_ball1).trans (by rw [hscale_z])
    have hle_eighth : preciseRepresentative volume (W1p.value v) y / bk ≤ 1 / 8 := by
      rw [← hrep_z]; exact hvk_half z hz_closed
    have hμ_ge : (1 / 2 : ℝ) ≤ c2RenormFactors δ m k₀ k :=
      (c2RenormFactors_mem_Icc hm hm_le k).1
    calc preciseRepresentative volume (W1p.value v) y
        ≤ (1 / 8 : ℝ) * bk := (div_le_iff₀ hbk_pos).1 hle_eighth
      _ = (2⁻¹ : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ (2 * (k + 1)) * (ak * (1 / 2 : ℝ)) := by
          dsimp [bk]; rw [mul_add, pow_add]; ring
      _ ≤ (2⁻¹ : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ (2 * (k + 1)) * (ak * c2RenormFactors δ m k₀ k) := by
          gcongr
      _ = (2⁻¹ : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ (2 * (k + 1)) * c2RenormProd δ m k₀ (k + 1) := by
          rw [c2RenormProd_succ]

end Helpers

/-! ### 2. $C^2$ Regularity at Interior Zero Points and Free-Boundary Points -/

section C2Regularity

variable (n : ℕ)
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

/-- **$C^2$ regularity at an interior zero point** for nonnegative local energy minimizers with
an $\mathrm{o}(t)$ modulus-of-continuity potential `σ`: there exist a universal constant `C > 0`
(depending only on `n`) and a modulus of continuity `ω` (depending only on `n`, `M`, and `σ`)
such that for every nonnegative local minimizer `u ∈ W^{1,2}(B_1(0))` bounded by `M_u` a.e. on
`B_{3/4}(0)` and every `x₀ ∈ B_{1/2}(0)` with `uRep(x₀) = 0`,
`|uRep(x)| ≤ C * (M_u + √M) * ‖x - x₀‖ ^ 2 * ω(‖x - x₀‖)` for all `x ∈ B_{1/4}(x₀)`. -/
theorem exists_c2_regularity_at_zero_point :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : ℝ → ℝ} {M : ℝ},
        Measurable σ →
        (∀ t, |σ t| ≤ M) →
        0 ≤ M →
        IsModulusOfContinuity σ →
        Tendsto (fun t ↦ σ t / t) (𝓝[>] 0) (𝓝 0) →
        ∃ ω : ℝ → ℝ, IsModulusOfContinuity ω ∧
          ∀ {M_u : ℝ},
            0 ≤ M_u →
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
                    C * (M_u + √M) * ‖x - x₀‖ ^ 2 * ω ‖x - x₀‖ := by
  obtain ⟨δ, hδ, hflat⟩ := exists_delta_flatness_autonomous n (by norm_num : (0 : ℝ) < 1 / 8)
  let C : ℝ := 16 * max 1 (√(δ⁻¹))
  have hC : 0 < C := by
    have h1 : (1 : ℝ) ≤ max 1 (√(δ⁻¹)) := le_max_left _ _
    dsimp [C]; linarith
  refine ⟨C, hC, fun {σ M} hσ_meas hσ_bdd hM hσ hσ_lo ↦ ?_⟩
  rcases hM.eq_or_lt with rfl | hM_pos
  · refine ⟨0, isModulusOfContinuity_zero, fun {M_u} hMu {u} hu hu_nn _ {x₀} hx₀ hu_zero x hx ↦ ?_⟩
    have hσ_eq0 : (fun _ : Euc ↦ σ) = fun _ _ ↦ (0 : ℝ) := by
      ext _ t
      exact abs_nonpos_iff.1 (hσ_bdd t)
    rw [hσ_eq0] at hu
    have hball34 := ballOpen_quarter_le_ballOpen_three_quarters hx₀
    have hx₀_34 : x₀ ∈ Metric.ball (0 : Euc) (3 / 4) :=
      Metric.ball_subset_ball (by norm_num) hx₀
    have hux0 : preciseRepresentative volume (W1p.value u) x = 0 :=
      preciseRepresentative_eq_zero_on_ball_three_quarters_of_zero_potential
        hu hu_nn hx₀_34 hu_zero x (hball34 hx)
    simp [hux0]
  · have hσ_bd_nn : ∀ t ≥ 0, σ t ≤ M := fun t _ ↦ (le_abs_self _).trans (hσ_bdd t)
    let m : ℝ → ℝ := c2SlopeModulus δ M σ
    have hm : IsModulusOfContinuity m :=
      isModulusOfContinuity_c2SlopeModulus hδ hM_pos hσ hσ_bd_nn hσ_lo
    obtain ⟨k₀, hm_le⟩ :=
      exists_pow_half_c2SlopeModulus_le hδ hM_pos hσ hσ_bd_nn hσ_lo
    let ω : ℝ → ℝ := fun ρ ↦ c2Modulus δ m k₀ (4 * ρ)
    have hω : IsModulusOfContinuity ω :=
      (isModulusOfContinuity_c2Modulus hδ hm hm_le).comp
        (isModulusOfContinuity_id.const_mul (by norm_num))
    refine ⟨ω, hω, fun {M_u} hMu {u} hu hu_nn hu_le {x₀} hx₀ hu_zero x hx ↦ ?_⟩
    have hσ_unc : Measurable (Function.uncurry fun _ : Euc ↦ σ) :=
      hσ_meas.comp measurable_snd
    have hball34 : ballOpen x₀ (1 / 4) ≤ ballOpen (0 : Euc) (3 / 4) :=
      ballOpen_quarter_le_ballOpen_three_quarters hx₀
    have hball1 : ballOpen x₀ (1 / 4) ≤ ballOpen (0 : Euc) 1 :=
      hball34.trans (ballOpen_mono (by norm_num))
    let K : ℝ := M_u + √(M / δ)
    have hK_ge : √(M / δ) ≤ K := by dsimp [K]; linarith
    have hK_pos : 0 < K := (Real.sqrt_pos.2 (div_pos hM_pos hδ)).trans_le hK_ge
    have hMu_le_K : M_u ≤ K := by dsimp [K]; linarith [Real.sqrt_nonneg (M / δ)]
    have hK_le : K ≤ max 1 (√(δ⁻¹)) * (M_u + √M) := by
      dsimp [K]
      rw [div_eq_inv_mul, Real.sqrt_mul (inv_nonneg.2 hδ.le) M, mul_add]
      exact add_le_add (le_mul_of_one_le_left hMu (le_max_left _ _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg M))
    have hq : (0 : ℝ) < 1 / 4 := by norm_num
    let v := rescaleW1p x₀ hq hK_pos (W1p.restrictL hball1 u)
    let σtilde : ℝ → ℝ := fun t ↦ ((1 / 4 : ℝ) / K) ^ 2 * σ (K * t)
    have hσtilde_meas : Measurable σtilde :=
      measurable_const.mul (hσ_meas.comp (measurable_const.mul measurable_id))
    have hσtilde_bdd : ∀ t, |σtilde t| ≤ ((1 / 4 : ℝ) / K) ^ 2 * M := fun t ↦ by
      dsimp [σtilde]
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hσ_bdd _) (sq_nonneg _)
    have hσtilde_0 : σtilde 0 = 0 := by dsimp [σtilde]; rw [mul_zero, hσ.map_zero, mul_zero]
    have hσtilde_nn : ∀ t ≥ 0, 0 ≤ σtilde t := fun t ht ↦
      mul_nonneg (sq_nonneg _) (hσ.nonneg (mul_nonneg hK_pos.le ht))
    have hσtilde_dom : ∀ t ≥ 0, σtilde t ≤ min (δ / 4) (t * m t) := fun t ht ↦ by
      have hle_half : σtilde t ≤ (2⁻¹ / K) ^ 2 * σ (K * t) := by
        dsimp [σtilde]
        have hcoef : ((1 / 4 : ℝ) / K) ^ 2 ≤ (2⁻¹ / K) ^ 2 := by
          gcongr; norm_num
        exact mul_le_mul_of_nonneg_right hcoef (hσ.nonneg (mul_nonneg hK_pos.le ht))
      exact hle_half.trans
        (div_sq_mul_le_c2SlopeModulus hδ hM_pos hσ hσ_bd_nn hσ_lo hK_ge ht)
    have hv_min : IsLocalEnergyMinimizer (fun _ ↦ σtilde) v :=
      isLocalEnergyMinimizer_rescaleW1p_restrictL x₀ hq hK_pos hball1 hu
    have hv_range : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Euc) 1),
        0 ≤ W1p.value v y ∧ W1p.value v y ≤ 1 := by
      have hu_on_q : ∀ᵐ z ∂volume.restrict (Metric.ball x₀ (1 / 4)),
          0 ≤ W1p.value (W1p.restrictL hball1 u) z ∧
            W1p.value (W1p.restrictL hball1 u) z ≤ M_u := by
        filter_upwards [W1p.value_restrictL_ae hball1 u,
          ae_restrict_of_ae_restrict_of_subset hball1 hu_nn,
          ae_restrict_of_ae_restrict_of_subset hball34 hu_le] with z h1 h2 h3
        rw [h1]
        exact ⟨h2, h3⟩
      have hpull := ae_affineMap_open x₀ hq (U := ballOpen (0 : Euc) 1)
        (V := ballOpen x₀ (1 / 4)) (mapsTo_affineMap_ball x₀ hq) hu_on_q
      filter_upwards [value_rescaleW1p_ae x₀ hq hK_pos (W1p.restrictL hball1 u),
        hpull] with y h1 ⟨h2, h3⟩
      rw [h1]
      exact ⟨div_nonneg h2 hK_pos.le, (div_le_one hK_pos).2 (h3.trans hMu_le_K)⟩
    have hv_zero : preciseRepresentative volume (W1p.value v) 0 = 0 := by
      rw [preciseRepresentative_rescaleW1p_eq hσ_unc (fun _ t ↦ hσ_bdd t) hu x₀ hq hK_pos hball1
        (Metric.mem_ball_self one_pos), smul_zero, add_zero, hu_zero, zero_div]
    have hpre := prezoom_dyadic_decay hflat hσtilde_meas hσtilde_bdd hσtilde_0 hσtilde_nn
      (fun t ht ↦ ((hσtilde_dom t ht).trans (min_le_left _ _)).trans (by linarith))
      hv_min hv_range hv_zero
    have hrenorm := c2_renorm_dyadic_decay hm hm_le hflat hσtilde_meas hσtilde_bdd hσtilde_0
      hσtilde_nn (fun t ht ↦ (hσtilde_dom t ht).trans (min_le_right _ _))
      hv_min hv_range hv_zero (hpre k₀)
    have hσtilde_unc : Measurable (Function.uncurry fun _ : Euc ↦ σtilde) :=
      hσtilde_meas.comp measurable_snd
    have hv_nn : ∀ y ∈ Metric.ball (0 : Euc) 1,
        0 ≤ preciseRepresentative volume (W1p.value v) y :=
      preciseRepresentative_nonneg_of_ae_nonneg hσtilde_unc (fun _ t ↦ hσtilde_bdd t) hv_min
        (hv_range.mono fun _ h ↦ h.1)
    have hv_le1 : ∀ y ∈ Metric.ball (0 : Euc) 1,
        preciseRepresentative volume (W1p.value v) y ≤ 1 :=
      preciseRepresentative_le_of_ae_le hσtilde_unc (fun _ t ↦ hσtilde_bdd t) hv_min
        (hv_range.mono fun _ h ↦ h.2)
    let vExt : Euc → ℝ := fun y ↦
      if ‖y‖ < 1 then preciseRepresentative volume (W1p.value v) y else 0
    have hvExt_bd : ∀ y : Euc, ‖y‖ ≤ 1 / 2 → |vExt y| ≤ 1 := by
      intro y hy
      have hy_lt : ‖y‖ < 1 := by linarith
      have hy_ball : y ∈ Metric.ball (0 : Euc) 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hy_lt
      dsimp [vExt]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hy_lt h, abs_of_nonneg (hv_nn y hy_ball)]
      exact hv_le1 y hy_ball
    have hvExt_dyadic : ∀ k : ℕ, ∀ y : Euc, ‖y‖ ≤ (2⁻¹ : ℝ) ^ (k₀ + k) →
        |vExt y| ≤ (2⁻¹ : ℝ) ^ k₀ * (2⁻¹ : ℝ) ^ (2 * k) * c2RenormProd δ m k₀ k := by
      intro k y hy
      dsimp [vExt]
      split_ifs with hy_lt
      · have hy_ball : y ∈ Metric.ball (0 : Euc) 1 := by
          simpa [Metric.mem_ball, dist_zero_right] using hy_lt
        rw [abs_of_nonneg (hv_nn y hy_ball)]
        exact hrenorm k y hy_lt hy
      · rw [abs_zero]
        have := c2RenormProd_nonneg hm hm_le k
        positivity
    have hv_pt : ∀ y ∈ Metric.ball (0 : Euc) 1,
        preciseRepresentative volume (W1p.value v) y ≤ ‖y‖ ^ 2 * c2Modulus δ m k₀ ‖y‖ := by
      intro y hy
      have hy_lt : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
      rcases le_or_gt ‖y‖ (1 / 2) with hy_small | hy_large
      · have h1 := norm_le_sq_mul_c2Modulus_of_dyadic hm hm_le hvExt_bd hvExt_dyadic hy_small
        dsimp [vExt] at h1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hy_lt h, abs_of_nonneg (hv_nn y hy)] at h1
        exact h1
      · rw [c2Modulus_def]
        have h1_le_2k : (1 : ℝ) ≤ (2 : ℝ) ^ k₀ := one_le_pow₀ (by norm_num)
        have h1_le_22k : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k₀) := one_le_pow₀ (by norm_num)
        have hhalf_lt : (2⁻¹ : ℝ) ^ (0 + 1) < (2 : ℝ) ^ k₀ * ‖y‖ := by
          have h1 : (2⁻¹ : ℝ) ^ (0 + 1) < ‖y‖ := by simpa using hy_large
          exact h1.trans_le (le_mul_of_one_le_left (norm_nonneg y) h1_le_2k)
        have hmod_ge : 1 ≤ dyadicModulus (c2RenormProd δ m k₀) ((2 : ℝ) ^ k₀ * ‖y‖) := by
          simpa [c2RenormProd_zero] using
            le_dyadicModulus_of_pow_lt (antitone_c2RenormProd hm hm_le)
              (c2RenormProd_nonneg hm hm_le) 0 hhalf_lt
        have hsq_ge : 1 ≤ 4 * (2 : ℝ) ^ (2 * k₀) * ‖y‖ ^ 2 := by
          have h4y : 1 ≤ 4 * ‖y‖ ^ 2 := by nlinarith
          calc (1 : ℝ) ≤ 4 * ‖y‖ ^ 2 := h4y
            _ = 4 * 1 * ‖y‖ ^ 2 := by ring
            _ ≤ 4 * (2 : ℝ) ^ (2 * k₀) * ‖y‖ ^ 2 := by gcongr
        calc preciseRepresentative volume (W1p.value v) y
            ≤ 1 := hv_le1 y hy
          _ ≤ 4 * (2 : ℝ) ^ (2 * k₀) * ‖y‖ ^ 2 * 1 := by linarith
          _ ≤ 4 * (2 : ℝ) ^ (2 * k₀) * ‖y‖ ^ 2 *
                dyadicModulus (c2RenormProd δ m k₀) ((2 : ℝ) ^ k₀ * ‖y‖) := by gcongr
          _ = ‖y‖ ^ 2 * (4 * (2 : ℝ) ^ (2 * k₀) *
                dyadicModulus (c2RenormProd δ m k₀) ((2 : ℝ) ^ k₀ * ‖y‖)) := by ring
    let y : Euc := (4 : ℝ) • (x - x₀)
    have hy_norm : ‖y‖ = 4 * ‖x - x₀‖ := by
      dsimp [y]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hy_ball : y ∈ Metric.ball (0 : Euc) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hy_norm]
      rw [Metric.mem_ball, dist_eq_norm] at hx
      linarith
    have hscale_y : x₀ + (1 / 4 : ℝ) • y = x := by
      dsimp [y]; rw [smul_smul]; norm_num
    have hrep_y :
        preciseRepresentative volume (W1p.value v) y =
          preciseRepresentative volume (W1p.value u) x / K :=
      (preciseRepresentative_rescaleW1p_eq hσ_unc (fun _ t ↦ hσ_bdd t) hu x₀ hq hK_pos
        hball1 hy_ball).trans (by rw [hscale_y])
    have hu_x_le :
        preciseRepresentative volume (W1p.value u) x ≤
          16 * K * ‖x - x₀‖ ^ 2 * ω ‖x - x₀‖ := by
      have h1 : preciseRepresentative volume (W1p.value u) x / K ≤
          ‖y‖ ^ 2 * c2Modulus δ m k₀ ‖y‖ := by
        rw [← hrep_y]; exact hv_pt y hy_ball
      have h2 := (div_le_iff₀ hK_pos).1 h1
      rw [hy_norm] at h2
      calc preciseRepresentative volume (W1p.value u) x
          ≤ (4 * ‖x - x₀‖) ^ 2 * c2Modulus δ m k₀ (4 * ‖x - x₀‖) * K := h2
        _ = 16 * K * ‖x - x₀‖ ^ 2 * ω ‖x - x₀‖ := by dsimp [ω]; ring
    have hu_x_nn : 0 ≤ preciseRepresentative volume (W1p.value u) x :=
      preciseRepresentative_nonneg_of_ae_nonneg hσ_unc (fun _ t ↦ hσ_bdd t) hu hu_nn x (hball1 hx)
    have hω_nn : 0 ≤ ω ‖x - x₀‖ := hω.nonneg (norm_nonneg _)
    rw [abs_of_nonneg hu_x_nn]
    calc preciseRepresentative volume (W1p.value u) x
        ≤ 16 * K * ‖x - x₀‖ ^ 2 * ω ‖x - x₀‖ := hu_x_le
      _ ≤ 16 * (max 1 (√(δ⁻¹)) * (M_u + √M)) * ‖x - x₀‖ ^ 2 * ω ‖x - x₀‖ := by gcongr
      _ = C * (M_u + √M) * ‖x - x₀‖ ^ 2 * ω ‖x - x₀‖ := by dsimp [C]; ring

/-- **$C^2$ regularity at one-phase free-boundary points** under the `B_{3/4}(0)` upper bound:
for any nonnegative local minimizer `u ∈ W^{1,2}(B_1(0))` of a measurable bounded modulus of
continuity `σ` with `σ(t) = o(t)` as `t → 0⁺` and `u ≤ M_u` a.e. on `B_{3/4}(0)`, and any
`x₀ ∈ ∂{u > 0} ∩ B_{1/2}(0)`, there holds
`|uRep(x)| ≤ C * (M_u + √M) * ‖x - x₀‖ ^ 2 * ω(‖x - x₀‖)` for all `x ∈ B_{1/4}(x₀)`. -/
theorem exists_c2_regularity_at_freeBoundary_ball_three_quarters :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : ℝ → ℝ} {M : ℝ},
        Measurable σ →
        (∀ t, |σ t| ≤ M) →
        0 ≤ M →
        IsModulusOfContinuity σ →
        Tendsto (fun t ↦ σ t / t) (𝓝[>] 0) (𝓝 0) →
        ∃ ω : ℝ → ℝ, IsModulusOfContinuity ω ∧
          ∀ {M_u : ℝ},
            0 ≤ M_u →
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
                    C * (M_u + √M) * ‖x - x₀‖ ^ 2 * ω ‖x - x₀‖ := by
  obtain ⟨C, hC, hc2⟩ := exists_c2_regularity_at_zero_point n
  refine ⟨C, hC, fun {σ M} hσ_meas hσ_bdd hM hσ hσ_lo ↦ ?_⟩
  obtain ⟨ω, hω, hbound⟩ := hc2 hσ_meas hσ_bdd hM hσ hσ_lo
  refine ⟨ω, hω, fun {M_u} hMu {u} hu hu_nn hu_le {x₀} hx₀ x hx ↦ ?_⟩
  have hσ_unc : Measurable (Function.uncurry fun _ : Euc ↦ σ) :=
    hσ_meas.comp measurable_snd
  have hx₀_ball1 : x₀ ∈ (ballOpen (0 : Euc) 1 : Set Euc) :=
    Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hx₀.2
  have hu_zero : preciseRepresentative volume (W1p.value u) x₀ = 0 :=
    preciseRepresentative_eq_zero_of_mem_frontier_pos
      hσ_unc (fun _ t ↦ hσ_bdd t) hu hu_nn hx₀_ball1 hx₀.1
  exact hbound hMu hu hu_nn hu_le hx₀.2 hu_zero x hx

/-- **$C^2$ regularity at the free boundary** for nonnegative local minimizers with $\mathrm{o}(t)$
potentials: there exist a universal constant `C > 0` (depending only on `n`) and a modulus of
continuity `ω` (depending only on `n`, `M`, and `σ`) such that for every nonnegative local
minimizer `u ∈ W^{1,2}(B_1(0))` with `u ≤ M_u` a.e. on `B_1(0)` and every
`x₀ ∈ ∂{u > 0} ∩ B_{1/2}(0)`, there holds
`|uRep(x)| ≤ C * (M_u + √M) * ‖x - x₀‖ ^ 2 * ω(‖x - x₀‖)` for all `x ∈ B_{1/4}(x₀)`. -/
theorem exists_c2_regularity_at_freeBoundary :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : ℝ → ℝ} {M : ℝ},
        Measurable σ →
        (∀ t, |σ t| ≤ M) →
        0 ≤ M →
        IsModulusOfContinuity σ →
        Tendsto (fun t ↦ σ t / t) (𝓝[>] 0) (𝓝 0) →
        ∃ ω : ℝ → ℝ, IsModulusOfContinuity ω ∧
          ∀ {M_u : ℝ},
            0 ≤ M_u →
            ∀ {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2},
              IsLocalEnergyMinimizer (fun _ ↦ σ) u →
              (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
                0 ≤ W1p.value u x) →
              (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
                W1p.value u x ≤ M_u) →
              ∀ {x₀ : EuclideanSpace ℝ (Fin (n + 1))},
                x₀ ∈ frontier {x | 0 < preciseRepresentative volume (W1p.value u) x} ∩
                  Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) →
                ∀ x ∈ Metric.ball x₀ (1 / 4),
                  |preciseRepresentative volume (W1p.value u) x| ≤
                    C * (M_u + √M) * ‖x - x₀‖ ^ 2 * ω ‖x - x₀‖ := by
  obtain ⟨C, hC, hc2⟩ := exists_c2_regularity_at_freeBoundary_ball_three_quarters n
  refine ⟨C, hC, fun {σ M} hσ_meas hσ_bdd hM hσ hσ_lo ↦ ?_⟩
  obtain ⟨ω, hω, hbound⟩ := hc2 hσ_meas hσ_bdd hM hσ hσ_lo
  refine ⟨ω, hω, fun {M_u} hMu {u} hu hu_nn hu_le {x₀} hx₀ x hx ↦ ?_⟩
  have hu_le34 : ∀ᵐ z ∂volume.restrict (Metric.ball (0 : Euc) (3 / 4)), W1p.value u z ≤ M_u :=
    ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (by norm_num)) hu_le
  exact hbound hMu hu hu_nn hu_le34 hx₀ x hx

/-- Vanishing Fréchet derivative and `o(‖x - x₀‖ ^ 2)` quadratic decay of the precise
representative at every free-boundary point `x₀ ∈ ∂{u > 0} ∩ B_{1/2}(0)` when `σ(t) = o(t)`. -/
theorem hasFDerivAt_zero_and_isLittleO_sq_at_freeBoundary
    {σ : ℝ → ℝ} {M M_u : ℝ}
    (hσ_meas : Measurable σ)
    (hσ_bdd : ∀ t, |σ t| ≤ M)
    (hM : 0 ≤ M)
    (hσ : IsModulusOfContinuity σ)
    (hσ_lo : Tendsto (fun t ↦ σ t / t) (𝓝[>] 0) (𝓝 0))
    (hMu : 0 ≤ M_u)
    {u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2}
    (hu : IsLocalEnergyMinimizer (fun _ ↦ σ) u)
    (hu_nn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      0 ≤ W1p.value u x)
    (hu_le : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      W1p.value u x ≤ M_u)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hx₀ : x₀ ∈ frontier {x | 0 < preciseRepresentative volume (W1p.value u) x} ∩
      Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)) :
    HasFDerivAt (preciseRepresentative volume (W1p.value u))
        (0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) x₀ ∧
      (fun x ↦ preciseRepresentative volume (W1p.value u) x) =o[𝓝 x₀]
        fun x ↦ ‖x - x₀‖ ^ 2 := by
  obtain ⟨C, hC, hc2⟩ := exists_c2_regularity_at_freeBoundary n
  obtain ⟨ω, hω, hbound⟩ := hc2 hσ_meas hσ_bdd hM hσ hσ_lo
  have hσ_unc : Measurable (Function.uncurry fun _ : Euc ↦ σ) :=
    hσ_meas.comp measurable_snd
  have hx₀_ball1 : x₀ ∈ (ballOpen (0 : Euc) 1 : Set Euc) :=
    Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hx₀.2
  have hu_zero : preciseRepresentative volume (W1p.value u) x₀ = 0 :=
    preciseRepresentative_eq_zero_of_mem_frontier_pos
      hσ_unc (fun _ t ↦ hσ_bdd t) hu hu_nn hx₀_ball1 hx₀.1
  have hnorm_lim0 : Tendsto (fun x : Euc ↦ ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
    have h1 := ((continuous_id : Continuous (fun x : Euc ↦ x)).sub
      (continuous_const (y := x₀))).norm.tendsto x₀
    simpa using h1
  have hnorm_lim : Tendsto (fun x : Euc ↦ ‖x - x₀‖) (𝓝 x₀) (𝓝[≥] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hnorm_lim0
      (Filter.Eventually.of_forall fun x ↦ mem_Ici.2 (norm_nonneg _))
  have hω_lim : Tendsto (fun x : Euc ↦ C * (M_u + √M) * ω ‖x - x₀‖) (𝓝 x₀) (𝓝 0) := by
    have h1 := (hω.tendsto_zero.comp hnorm_lim).const_mul (C * (M_u + √M))
    simpa using h1
  have hlo_sq :
      (fun x ↦ preciseRepresentative volume (W1p.value u) x) =o[𝓝 x₀]
        fun x ↦ ‖x - x₀‖ ^ 2 := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hev_ball : ∀ᶠ x in 𝓝 x₀, x ∈ Metric.ball x₀ (1 / 4) :=
      Metric.ball_mem_nhds x₀ (by norm_num)
    have hev_ω : ∀ᶠ x in 𝓝 x₀, C * (M_u + √M) * ω ‖x - x₀‖ ≤ c :=
      (hω_lim.eventually (gt_mem_nhds hc)).mono fun _ h ↦ h.le
    filter_upwards [hev_ball, hev_ω] with x hx_ball hx_ω
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
    calc |preciseRepresentative volume (W1p.value u) x|
        ≤ C * (M_u + √M) * ‖x - x₀‖ ^ 2 * ω ‖x - x₀‖ := hbound hMu hu hu_nn hu_le hx₀ x hx_ball
      _ = (C * (M_u + √M) * ω ‖x - x₀‖) * ‖x - x₀‖ ^ 2 := by ring
      _ ≤ c * ‖x - x₀‖ ^ 2 := mul_le_mul_of_nonneg_right hx_ω (sq_nonneg _)
  refine ⟨?_, hlo_sq⟩
  rw [hasFDerivAt_iff_isLittleO]
  have hfun : (fun x : Euc ↦ preciseRepresentative volume (W1p.value u) x -
      preciseRepresentative volume (W1p.value u) x₀ -
      (0 : Euc →L[ℝ] ℝ) (x - x₀)) =
      fun x : Euc ↦ preciseRepresentative volume (W1p.value u) x := by
    ext x; simp [hu_zero]
  rw [hfun]
  have hsq_lo : (fun x : Euc ↦ ‖x - x₀‖ ^ 2) =o[𝓝 x₀] fun x : Euc ↦ x - x₀ := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hev : ∀ᶠ x in 𝓝 x₀, ‖x - x₀‖ < c := hnorm_lim0.eventually (gt_mem_nhds hc)
    filter_upwards [hev] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hx.le (norm_nonneg _)
  exact hlo_sq.trans hsq_lo

end C2Regularity

/-! ### 3. Non-Vacuity Witnesses -/

section NonVacuity

variable (n : ℕ)
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

private lemma ae_value_zero_eq_zero :
    (W1p.value (0 : W1p volume (ballOpen (0 : Euc) 1) 2) : Euc → ℝ) =ᵐ[
      volume.restrict (Metric.ball (0 : Euc) 1)] 0 := by
  have h0 : W1p.value (0 : W1p volume (ballOpen (0 : Euc) 1) 2) = 0 := by
    rw [← W1p.valueL_apply, map_zero]
  rw [h0]
  exact Lp.coeFn_zero ℝ 2 (volume.restrict (Metric.ball (0 : Euc) 1))

private lemma preciseRepresentative_zero_eq_zero {x : Euc} (hx : x ∈ Metric.ball (0 : Euc) 1) :
    preciseRepresentative volume
      (W1p.value (0 : W1p volume (ballOpen (0 : Euc) 1) 2)) x = 0 :=
  abs_nonpos_iff.1 <| preciseRepresentative_abs_le_of_ae_abs_le (Omega := ballOpen (0 : Euc) 1)
    (σ := fun _ _ ↦ (0 : ℝ)) (M := 0) measurable_const (fun _ _ ↦ by simp)
    isLocalEnergyMinimizer_zero_zero (B := 0)
    ((ae_value_zero_eq_zero n).mono fun _ hy ↦ by rw [hy]; simp) x hx

/-- Non-vacuity witness for $C^2$ regularity at an interior zero point (`M = 0`): the zero
minimizer `u = 0` at `x₀ = 0 ∈ B_{1/2}(0)` with zero potential satisfies every hypothesis and
conclusion of `exists_c2_regularity_at_zero_point`. -/
theorem exists_c2_regularity_witness_zero :
    ∃ C : ℝ, 0 < C ∧ ∃ ω : ℝ → ℝ, IsModulusOfContinuity ω ∧
      let u0 : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2 := 0
      IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u0 ∧
      (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) ∧
      preciseRepresentative volume (W1p.value u0) 0 = 0 ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4),
        |preciseRepresentative volume (W1p.value u0) x| ≤
          C * (0 + √(0 : ℝ)) * ‖x - 0‖ ^ 2 * ω ‖x - 0‖ := by
  obtain ⟨C, hC, hc2⟩ := exists_c2_regularity_at_zero_point n
  obtain ⟨ω, hω, hbound⟩ := hc2 (σ := 0) (M := 0) measurable_const (fun _ ↦ by simp) le_rfl
    isModulusOfContinuity_zero (by simp)
  let u0 : W1p volume (ballOpen (0 : Euc) 1) 2 := 0
  have hnn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) 1), 0 ≤ W1p.value u0 x :=
    (ae_value_zero_eq_zero n).mono fun _ hx ↦ by dsimp only [u0]; rw [hx]; simp
  have hle : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) (3 / 4)), W1p.value u0 x ≤ 0 :=
    (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (by norm_num))
      (ae_value_zero_eq_zero n)).mono fun _ hx ↦ by dsimp only [u0]; rw [hx]; simp
  have hzero : preciseRepresentative volume (W1p.value u0) 0 = 0 :=
    preciseRepresentative_zero_eq_zero n (Metric.mem_ball_self one_pos)
  exact ⟨C, hC, ω, hω, isLocalEnergyMinimizer_zero_zero, Metric.mem_ball_self (by norm_num),
    hzero, hbound le_rfl isLocalEnergyMinimizer_zero_zero hnn hle
      (Metric.mem_ball_self (by norm_num)) hzero⟩

/-- Non-vacuity witness for $C^2$ regularity with a genuinely positive $\mathrm{o}(t)$ potential
`σ(t) = min 1 (t ^ 2)` (`M = 1 > 0`), showing that the renormalization branch of
`exists_c2_regularity_at_zero_point` is inhabited. -/
theorem exists_c2_regularity_witness_sq :
    ∃ C : ℝ, 0 < C ∧ ∃ ω : ℝ → ℝ, IsModulusOfContinuity ω ∧
      let σ : ℝ → ℝ := fun t ↦ min 1 (t ^ 2)
      let u0 : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2 := 0
      IsModulusOfContinuity σ ∧
      Tendsto (fun t ↦ σ t / t) (𝓝[>] 0) (𝓝 0) ∧
      IsLocalEnergyMinimizer (fun _ ↦ σ) u0 ∧
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4),
        |preciseRepresentative volume (W1p.value u0) x| ≤
          C * (0 + √(1 : ℝ)) * ‖x - 0‖ ^ 2 * ω ‖x - 0‖ := by
  let σ : ℝ → ℝ := fun t ↦ min 1 (t ^ 2)
  have hσ_cont : Continuous σ := continuous_const.min (continuous_pow 2)
  have hσ_meas : Measurable σ := hσ_cont.measurable
  have hσ_bdd : ∀ t, |σ t| ≤ 1 := fun t ↦ by
    rw [abs_of_nonneg (le_min zero_le_one (sq_nonneg t))]
    exact min_le_left 1 (t ^ 2)
  have hσ_mod : IsModulusOfContinuity σ := by
    rw [isModulusOfContinuity_iff]
    refine ⟨hσ_cont.continuousOn, fun a ha b _ hab ↦ ?_, by simp [σ]⟩
    exact min_le_min le_rfl (pow_le_pow_left₀ ha hab 2)
  have hσ_lo : Tendsto (fun t ↦ σ t / t) (𝓝[>] 0) (𝓝 0) := by
    have hev : (fun t ↦ σ t / t) =ᶠ[𝓝[>] (0 : ℝ)] id := by
      have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
        Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hmem] with t ht
      have ht_sq : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      dsimp [σ]
      rw [min_eq_right ht_sq, sq, mul_div_cancel_right₀ t ht.1.ne']
    exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' hev.symm
  let u0 : W1p volume (ballOpen (0 : Euc) 1) 2 := 0
  have hu0_min : IsLocalEnergyMinimizer (fun _ ↦ σ) u0 := by
    rw [isLocalEnergyMinimizer_iff]
    intro U hU
    rw [isEnergyMinimizer_iff]
    intro v _
    have h0_eq : W1p.restrictL hU u0 = 0 := map_zero _
    rw [h0_eq, dirichletPotentialEnergy_def, dirichletPotentialEnergy_def]
    have hzero_val : (W1p.value (0 : W1p volume U 2) : Euc → ℝ) =ᵐ[
        volume.restrict (U : Set Euc)] 0 := by
      rw [← W1p.valueL_apply, map_zero]
      exact Lp.coeFn_zero ℝ 2 (volume.restrict (U : Set Euc))
    have hzero_grad : (W1p.gradient (0 : W1p volume U 2) : Euc → Euc) =ᵐ[
        volume.restrict (U : Set Euc)] 0 := by
      rw [← W1p.gradientL_apply, map_zero]
      exact Lp.coeFn_zero Euc 2 (volume.restrict (U : Set Euc))
    have hJ0 : ∫ x in (U : Set Euc),
        ((1 / 2 : ℝ) * ‖W1p.gradient (0 : W1p volume U 2) x‖ ^ 2 +
          σ (W1p.value (0 : W1p volume U 2) x)) = 0 := by
      have hae : (fun x ↦ (1 / 2 : ℝ) * ‖W1p.gradient (0 : W1p volume U 2) x‖ ^ 2 +
          σ (W1p.value (0 : W1p volume U 2) x)) =ᵐ[volume.restrict (U : Set Euc)]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hzero_grad, hzero_val] with x hg hv
        rw [hg, hv]; simp [σ]
      rw [integral_congr_ae hae, integral_zero]
    rw [hJ0]
    exact integral_nonneg fun x ↦ add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (le_min zero_le_one (sq_nonneg _))
  obtain ⟨C, hC, hc2⟩ := exists_c2_regularity_at_zero_point n
  obtain ⟨ω, hω, hbound⟩ := hc2 hσ_meas hσ_bdd zero_le_one hσ_mod hσ_lo
  have hnn : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) 1), 0 ≤ W1p.value u0 x :=
    (ae_value_zero_eq_zero n).mono fun _ hx ↦ by dsimp only [u0]; rw [hx]; simp
  have hle : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Euc) (3 / 4)), W1p.value u0 x ≤ 0 :=
    (ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (by norm_num))
      (ae_value_zero_eq_zero n)).mono fun _ hx ↦ by dsimp only [u0]; rw [hx]; simp
  have hzero : preciseRepresentative volume (W1p.value u0) 0 = 0 :=
    preciseRepresentative_zero_eq_zero n (Metric.mem_ball_self one_pos)
  refine ⟨C, hC, ω, hω, hσ_mod, hσ_lo, hu0_min, ?_⟩
  exact hbound le_rfl hu0_min hnn hle (Metric.mem_ball_self (by norm_num)) hzero

end NonVacuity

end Papers.arxiv_2508_14736

end
