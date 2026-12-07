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

public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
public import Papers.arxiv_2508_14736.EnergySetup
public import Papers.arxiv_2508_14736.AffineTranslation

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.MetricSpace.Holder
import Papers.arxiv_2508_14736.AffineScaling
import Papers.arxiv_2508_14736.CampanatoDecay
import Papers.arxiv_2508_14736.L2ToLInfty
import Papers.arxiv_2508_14736.TwoPhaseHolderStep

/-!
# Interior Hölder Regularity for Two-Phase Energy Minimizers

This module completes Proposition 3.1 (`\label{interior holder regularity}`) in Section 3 of
*Borderline regularity in singular free boundary problems* (`arXiv:2508.14736v1`,
`ASTU4-FINAL.tex`, lines 311–366), under standard Lean axioms.

Combining the dyadic constant-approximation decay (`exists_dyadic_const_approx` from
`TwoPhaseHolderStep`), interior `L²`-to-`L^∞` boundedness (`L2ToLInfty`), and Campanato's
embedding (`CampanatoDecay`), we prove for every `α ∈ (0, 1)` and any local minimizer
`u ∈ W^{1,2}(B_1(0))` of `dirichletPotentialEnergy σ` with `|σ(x, t)| ≤ M` (`M ≥ 0`):
1. **Interior `C^{0,α}` estimates on `B_{1/2}(0)`**
   (`exists_holderOnWith_preciseRepresentative_ball_half`,
   `exists_holderOnWith_preciseRepresentative_autonomous`): rescaling around arbitrary centers in
   `closedBall 0 (19 / 32)` yields uniform `L^∞` and `α`-Hölder bounds controlled by
   `C (‖u‖_{L²(B_1(0))} + √M)` for `preciseRepresentative volume (W1p.value u)` on
   `closedBall 0 (1 / 2)`.
2. **Local `C^{0,α}` regularity and interior continuity on general domains**
   (`holderOnWith_preciseRepresentative_closedBall_of_ballOpen_le`,
   `continuousOn_preciseRepresentative_of_isLocalEnergyMinimizer`): rescaling compactly contained
   balls `B_{2R}(x₀) ⊆ Ω` gives local `α`-Hölder continuity on `closedBall x₀ R` and continuity
   of `preciseRepresentative volume (W1p.value u)` throughout `Ω`.

## Source correspondence

* `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`), Section 3,
  Proposition 3.1 (`\label{interior holder regularity}`, lines 311–366):
  `exists_holderOnWith_preciseRepresentative_ball_half`,
  `exists_holderOnWith_preciseRepresentative_autonomous`,
  `holderOnWith_preciseRepresentative_closedBall_of_ballOpen_le`,
  `continuousOn_preciseRepresentative_of_isLocalEnergyMinimizer`.

## Formalization notes

* In `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`, Section 3, Proposition 3.1, line 314), the display
  estimate writes `‖u‖_{C^{0,α}(B_{1/2})} ≤ C ‖u‖_{L²(B_1)}` without the inhomogeneous potential
  scale `+ √M` (`|σ| ≤ M`). Because the normalization `|σ_*(x, t)| ≤ δ` in line 320 requires
  dividing `u` by `L ≥ √(M / δ)` in addition to `‖u‖_{L²(B_1)}`, a nonzero bounded potential can
  produce nonconstant minimizers of small `L²` norm relative to `√M`. The repaired bound includes
  `+ √M` (`C * (‖u‖_{L²(B_1)} + √M)`), reducing to `C * ‖u‖_{L²(B_1)}` when `M = 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti TauCeti.MeasureTheory
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Interior Hölder Regularity and Continuity -/

section MainTheorems

variable {n : ℕ}
local notation "Euc" => EuclideanSpace ℝ (Fin (n + 1))

private theorem exists_holderOnWith_preciseRepresentative_closedBall_aux
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : Euc → ℝ → ℝ} {M : ℝ},
        Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ M) → 0 ≤ M →
        ∀ {u : W1p volume (ballOpen (0 : Euc) 1) 2},
          IsLocalEnergyMinimizer σ u →
          let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
          (∀ x ∈ Metric.closedBall (0 : Euc) (19 / 32),
            |uRep x| ≤ C * (√(∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2) + √M)) ∧
          HolderOnWith
            (Real.toNNReal (C * (√(∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2) + √M)))
            ⟨α, hα0.le⟩ uRep (Metric.closedBall (0 : Euc) (19 / 32)) := by
  obtain ⟨r, δ, _, hr0, hr4, hδ0, _, _, hdyad⟩ := exists_dyadic_const_approx (n := n) hα0 hα1
  obtain ⟨C_inf, hC_inf, hLinf⟩ := exists_ae_abs_value_le_sqrt_setIntegral_add_sqrt_ball_one n
  let R₀ : ℝ := 3 / 8
  have hR₀ : 0 < R₀ := by norm_num
  let S' : Set Euc := Metric.closedBall (0 : Euc) (19 / 32)
  have hsub_ball1 : ∀ x ∈ S', Metric.closedBall x R₀ ⊆ Metric.ball (0 : Euc) 1 := by
    intro x hx y hy
    rw [Metric.mem_closedBall] at hx hy; dsimp only [R₀] at hy
    rw [Metric.mem_ball]; linarith [dist_triangle y x 0]
  let volR₀ : ℝ := volume.real (Metric.ball (0 : Euc) R₀)
  have hvolR₀ : 0 < volR₀ := Metric.measureReal_ball_pos volume 0 hR₀
  let K_scale : ℝ := max (√(volR₀⁻¹)) (√(δ⁻¹))
  have hK_scale : 0 < K_scale :=
    lt_of_lt_of_le (Real.sqrt_pos.2 (inv_pos.2 hvolR₀)) (le_max_left _ _)
  have h1_2α : (0 : ℝ) < 1 - (2 : ℝ) ^ (-α) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hα0))
  let C_hol : ℝ := 2 * (2 : ℝ) ^ α *
    ((2 : ℝ) ^ (n + 1) / (1 - (2 : ℝ) ^ (-α)) *
      (2 * (r⁻¹) ^ (n + 1) * (r⁻¹) ^ α * R₀ ^ (-α) * K_scale) +
      √(volR₀⁻¹) * R₀ ^ (-α))
  have hC_hol : 0 < C_hol := by positivity
  let C : ℝ := C_hol * (2 : ℝ) ^ α + C_inf + C_hol
  refine ⟨C, by positivity, ?_⟩
  intro σ M hσ_meas hσ_bdd hM u hu uRep
  let N : ℝ := √(∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2) + √M
  have hN_nn : 0 ≤ N := by positivity
  have hu_memLp : ∀ x ∈ S', MemLp (W1p.value u) 2 (volume.restrict (Metric.closedBall x R₀)) :=
    fun x hx ↦ (Lp.memLp (W1p.value u)).mono_measure
      (Measure.restrict_mono (hsub_ball1 x hx) le_rfl)
  have hvol_cb_eq : ∀ x : Euc, volume.real (Metric.closedBall x R₀) = volR₀ := fun x ↦ by
    dsimp only [volR₀]
    have hae := (volume : Measure Euc).addHaar_closedBall_ae_eq_ball_of_ne_zero x R₀ hR₀.ne'
    rw [Measure.real, measure_congr hae, ← Measure.real,
      (volume : Measure Euc).addHaar_real_ball_of_pos x hR₀,
      (volume : Measure Euc).addHaar_real_ball_of_pos (0 : Euc) hR₀]
  have hvol_b_eq : ∀ x : Euc, volume.real (Metric.ball x R₀) = volR₀ := fun x ↦ by
    dsimp only [volR₀]
    rw [(volume : Measure Euc).addHaar_real_ball_of_pos x hR₀,
      (volume : Measure Euc).addHaar_real_ball_of_pos (0 : Euc) hR₀]
  have havg_bound : ∀ x ∈ S',
      ‖⨍ y in Metric.closedBall x R₀, W1p.value u y‖ ≤ √(volR₀⁻¹) * N := by
    intro x hx
    have hcb_fin : volume (Metric.closedBall x R₀) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hcb_pos : volume (Metric.closedBall x R₀) ≠ 0 :=
      (measure_closedBall_pos volume x hR₀).ne'
    have : IsFiniteMeasure (volume.restrict (Metric.closedBall x R₀)) :=
      isFiniteMeasure_restrict.2 hcb_fin
    have hmem := hu_memLp x hx
    have hnorm_avg : ‖⨍ y in Metric.closedBall x R₀, W1p.value u y‖ ≤
        ⨍ y in Metric.closedBall x R₀, ‖W1p.value u y‖ := by
      rw [setAverage_eq, setAverage_eq, norm_smul, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    have hcs := TauCeti.sq_setAverage_norm_le_setAverage_norm_sq hcb_pos hcb_fin
      (hmem.integrable one_le_two) (hmem.integrable_norm_pow two_ne_zero)
    have hint_mono : ∫ y in Metric.closedBall x R₀, ‖W1p.value u y‖ ^ 2 ≤
        ∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2 := by
      simp only [Real.norm_eq_abs, sq_abs]
      exact setIntegral_mono_set ((Lp.memLp (W1p.value u)).integrable_sq)
        (ae_of_all _ fun _ ↦ sq_nonneg _) (hsub_ball1 x hx).eventuallySubset
    have hsq_le : (⨍ y in Metric.closedBall x R₀, ‖W1p.value u y‖) ^ 2 ≤ (√(volR₀⁻¹) * N) ^ 2 := by
      have hN_ge : √(∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2) ≤ N :=
        le_add_of_nonneg_right (Real.sqrt_nonneg _)
      calc (⨍ y in Metric.closedBall x R₀, ‖W1p.value u y‖) ^ 2
          ≤ volR₀⁻¹ * ∫ y in Metric.closedBall x R₀, ‖W1p.value u y‖ ^ 2 := by
            refine hcs.trans_eq ?_; rw [setAverage_eq, smul_eq_mul, hvol_cb_eq x]
        _ ≤ volR₀⁻¹ * ∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2 :=
            mul_le_mul_of_nonneg_left hint_mono (by positivity)
        _ = (√(volR₀⁻¹) * √(∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity),
              Real.sq_sqrt (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)]
        _ ≤ (√(volR₀⁻¹) * N) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hN_ge (by positivity)) 2
    exact hnorm_avg.trans (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq_le)
  -- Dyadic decay around every `x ∈ S'`.
  let L : ℝ := K_scale * N
  have hdecay : ∀ x ∈ S', ∀ k : ℕ, ∃ a : ℝ,
      ⨍ y in Metric.ball x (R₀ * r ^ k), ‖W1p.value u y - a‖ ^ 2 ≤ (L * (r ^ k) ^ α) ^ 2 := by
    intro x hx k
    rcases eq_or_lt_of_le hN_nn with hN0 | hN_pos
    · refine ⟨0, ?_⟩
      have hsqrt0 : √(∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2) = 0 :=
        le_antisymm (by linarith [Real.sqrt_nonneg M, hN0.symm]) (Real.sqrt_nonneg _)
      have hint0 : ∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2 = 0 :=
        le_antisymm (Real.sqrt_eq_zero'.1 hsqrt0)
          (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)
      have hrk_sub : Metric.ball x (R₀ * r ^ k) ⊆ Metric.ball (0 : Euc) 1 :=
        (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall
            (mul_le_of_le_one_right hR₀.le (pow_le_one₀ hr0.le (by linarith))))).trans
          (hsub_ball1 x hx)
      have hint_sub : ∫ y in Metric.ball x (R₀ * r ^ k), ‖W1p.value u y - 0‖ ^ 2 ≤ 0 := by
        simp only [sub_zero, Real.norm_eq_abs, sq_abs]
        rw [← hint0]
        exact setIntegral_mono_set ((Lp.memLp (W1p.value u)).integrable_sq)
          (ae_of_all _ fun _ ↦ sq_nonneg _) hrk_sub.eventuallySubset
      rw [setAverage_eq, smul_eq_mul]
      exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hint_sub).trans (sq_nonneg _)
    · have hL_pos : 0 < L := mul_pos hK_scale hN_pos
      have hball_x : ballOpen x R₀ ≤ ballOpen (0 : Euc) 1 :=
        Metric.ball_subset_closedBall.trans (hsub_ball1 x hx)
      let v : W1p volume (ballOpen (0 : Euc) 1) 2 :=
        rescaleW1p x hR₀ hL_pos (W1p.restrictL hball_x u)
      let σv : Euc → ℝ → ℝ := fun z t ↦ (R₀ / L) ^ 2 * σ (x + R₀ • z) (L * t)
      have hv_min : IsLocalEnergyMinimizer σv v :=
        isLocalEnergyMinimizer_rescaleW1p_restrictL x hR₀ hL_pos hball_x hu
      have hσv_meas : Measurable (Function.uncurry σv) :=
        measurable_uncurry_scale0 hσ_meas x ((R₀ / L) ^ 2) R₀ L
      have hσv_bdd : ∀ z t, |σv z t| ≤ δ := fun z t ↦ by
        have hL_ge_M : √(δ⁻¹) * √M ≤ L :=
          mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _) hK_scale.le
        have hL_sq_M : δ⁻¹ * M ≤ L ^ 2 := by
          calc δ⁻¹ * M = (√(δ⁻¹) * √M) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 hδ0.le), Real.sq_sqrt hM]
            _ ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL_ge_M 2
        have hM_le_δL : M ≤ δ * L ^ 2 := by
          calc M = δ * (δ⁻¹ * M) := by field_simp [hδ0.ne']
            _ ≤ δ * L ^ 2 := mul_le_mul_of_nonneg_left hL_sq_M hδ0.le
        have hR₀_sq : R₀ ^ 2 ≤ 1 := by dsimp only [R₀]; norm_num
        dsimp only [σv]; rw [abs_mul, abs_of_nonneg (sq_nonneg _), div_pow]
        calc R₀ ^ 2 / L ^ 2 * |σ (x + R₀ • z) (L * t)|
            ≤ 1 / L ^ 2 * M := by gcongr; exact hσ_bdd _ _
          _ ≤ 1 / L ^ 2 * (δ * L ^ 2) := mul_le_mul_of_nonneg_left hM_le_δL (by positivity)
          _ = δ := by field_simp [hL_pos.ne']
      have hv_val : W1p.value v =ᵐ[volume.restrict (Metric.ball (0 : Euc) 1)]
          fun z ↦ W1p.value u (x + R₀ • z) / L := by
        filter_upwards [value_rescaleW1p_ae x hR₀ hL_pos (W1p.restrictL hball_x u),
          ae_affineMap_open x hR₀ (mapsTo_affineMap_ball x hR₀)
            (W1p.value_restrictL_ae hball_x u)] with z hz1 hz2
        rw [hz1, hz2]
      have hv_L2 : (⨍ z in Metric.ball (0 : Euc) 1, W1p.value v z ^ 2) ≤ 1 := by
        have hL_ge_u : √(volR₀⁻¹) * √(∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2) ≤ L :=
          mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
            (Real.sqrt_nonneg _) hK_scale.le
        have hL_sq_u : volR₀⁻¹ * ∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2 ≤ L ^ 2 := by
          calc volR₀⁻¹ * ∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2
              = (√(volR₀⁻¹) * √(∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 hvolR₀.le),
                  Real.sq_sqrt (setIntegral_nonneg measurableSet_ball fun _ _ ↦ sq_nonneg _)]
            _ ≤ L ^ 2 := pow_le_pow_left₀ (by positivity) hL_ge_u 2
        have hcongr := setAverage_const_mul_congr (s := Metric.ball (0 : Euc) 1)
          (f := fun z ↦ W1p.value v z ^ 2)
          (g := fun z ↦ W1p.value u (x + R₀ • z) ^ 2) (L⁻¹ ^ 2)
          (hv_val.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz, div_eq_inv_mul, mul_pow])
        have hint_mono : ∫ y in Metric.ball x R₀, W1p.value u y ^ 2 ≤
            ∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2 :=
          setIntegral_mono_set ((Lp.memLp (W1p.value u)).integrable_sq)
            (ae_of_all _ fun _ ↦ sq_nonneg _) hball_x.eventuallySubset
        rw [hcongr, ← setAverage_ball_affineMap x hR₀ one_pos (fun y ↦ W1p.value u y ^ 2), mul_one,
          setAverage_eq, smul_eq_mul, hvol_b_eq x]
        calc L⁻¹ ^ 2 * (volR₀⁻¹ * ∫ y in Metric.ball x R₀, W1p.value u y ^ 2)
            ≤ L⁻¹ ^ 2 * (volR₀⁻¹ * ∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hint_mono (by positivity)) (sq_nonneg _)
          _ ≤ L⁻¹ ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left hL_sq_u (sq_nonneg _)
          _ = 1 := by field_simp [hL_pos.ne']
      obtain ⟨a_seq, -, -, ha_decay, -⟩ := hdyad hσv_meas hσv_bdd hv_min hv_L2
      refine ⟨L * a_seq k, ?_⟩
      have hrk_pos : 0 < r ^ k := pow_pos hr0 k
      have hrk_le1 : r ^ k ≤ 1 := pow_le_one₀ hr0.le (by linarith)
      rw [setAverage_ball_affineMap x hR₀ hrk_pos,
        setAverage_const_mul_congr (s := Metric.ball (0 : Euc) (r ^ k)) (L ^ 2)
          (g := fun z ↦ (W1p.value v z - a_seq k) ^ 2)
          ((ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball hrk_le1) hv_val).mono
            fun z hz ↦ by
              dsimp only at hz ⊢; rw [Real.norm_eq_abs, sq_abs, hz]
              have := hL_pos.ne'; field_simp)]
      have hpow_eq : (r ^ k) ^ (2 * α) = ((r ^ k) ^ α) ^ 2 := by
        rw [← Real.rpow_natCast ((r ^ k) ^ α) 2, ← Real.rpow_mul (by positivity), mul_comm α]
        norm_num
      calc L ^ 2 * ⨍ z in Metric.ball (0 : Euc) (r ^ k), (W1p.value v z - a_seq k) ^ 2
          ≤ L ^ 2 * (r ^ k) ^ (2 * α) := mul_le_mul_of_nonneg_left (ha_decay k) (sq_nonneg _)
        _ = (L * (r ^ k) ^ α) ^ 2 := by rw [hpow_eq]; ring
  -- Campanato embedding on `S'`.
  have hα_nn : (0 : ℝ≥0) < ⟨α, hα0.le⟩ := by exact_mod_cast hα0
  have hcamp : HolderOnWith (Real.toNNReal (C_hol * N)) ⟨α, hα0.le⟩ uRep S' := by
    refine (holderOnWith_preciseRepresentative_of_dyadic_l2_average_decay
      (E := Euc) (F := ℝ) (μ := volume) (S := S')
      (r := r) (R₀ := R₀) (M := L) (B := √(volR₀⁻¹) * N) (α := ⟨α, hα0.le⟩)
      hr0 (by linarith) hR₀ hα_nn (by positivity) hu_memLp havg_bound hdecay).mono_const ?_
    refine Real.toNNReal_le_toNNReal (le_of_eq ?_)
    change 2 * (2 : ℝ) ^ α *
        ((2 : ℝ) ^ finrank ℝ Euc / (1 - (2 : ℝ) ^ (-α)) *
          (2 * (r⁻¹) ^ finrank ℝ Euc * (r⁻¹) ^ α * R₀ ^ (-α) * (K_scale * N)) +
          (√(volR₀⁻¹) * N) * R₀ ^ (-α)) = C_hol * N
    rw [finrank_euclideanSpace_fin]; dsimp only [C_hol]; ring
  have hhol_C : HolderOnWith (Real.toNNReal (C * N)) ⟨α, hα0.le⟩ uRep S' := by
    refine hcamp.mono_const (Real.toNNReal_le_toNNReal ?_)
    have hadd_pos : 0 ≤ C_hol * (2 : ℝ) ^ α + C_inf := by positivity
    exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hN_nn
  -- Combine `HolderOnWith` on `S'` with the a.e. `L^∞` bound on `B_{1/2}(0)`.
  refine ⟨?_, hhol_C⟩
  have hB0_ne : volume (Metric.ball (0 : Euc) (1 / 2)) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : Euc) (by norm_num : (0 : ℝ) < 1 / 2)).ne'
  have : NeBot (ae (volume.restrict (Metric.ball (0 : Euc) (1 / 2)))) :=
    ae_neBot.2 fun h0 ↦ hB0_ne <| by
      simpa only [Measure.restrict_apply_univ, FunLike.coe_zero, Pi.zero_apply] using
        congrArg (· Set.univ) h0
  have hae_uRep_B0 : W1p.value u =ᵐ[volume.restrict (Metric.ball (0 : Euc) (1 / 2))] uRep :=
    ae_restrict_of_ae_restrict_of_subset
      (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
      (W1p.ae_eq_preciseRepresentative u)
  obtain ⟨y₀, hy₀, hy₀_bdd⟩ : ∃ y₀ ∈ Metric.ball (0 : Euc) (1 / 2), |uRep y₀| ≤ C_inf * N := by
    have hev : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Euc) (1 / 2)),
        y ∈ Metric.ball (0 : Euc) (1 / 2) ∧ |uRep y| ≤ C_inf * N := by
      filter_upwards [self_mem_ae_restrict measurableSet_ball, hae_uRep_B0,
        hLinf hσ_meas hσ_bdd hM hu] with y hy1 hy2 hy3
      exact ⟨hy1, hy2 ▸ hy3⟩
    exact hev.exists
  have hy₀_S' : y₀ ∈ S' :=
    (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num : (1 / 2 : ℝ) ≤ 19 / 32))) hy₀
  intro x hx
  have hdist_le2 : dist x y₀ ≤ 2 := by
    rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball] at hy₀
    linarith [dist_triangle x 0 y₀, dist_comm (0 : Euc) y₀]
  have hd := hcamp.dist_le hx hy₀_S'
  rw [Real.dist_eq, Real.coe_toNNReal (C_hol * N) (by positivity)] at hd
  have hdist_uRep : |uRep x - uRep y₀| ≤ C_hol * N * (2 : ℝ) ^ α :=
    hd.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hdist_le2 hα0.le) (by positivity))
  calc |uRep x| = |(uRep x - uRep y₀) + uRep y₀| := by ring_nf
    _ ≤ |uRep x - uRep y₀| + |uRep y₀| := abs_add_le _ _
    _ ≤ C_hol * N * (2 : ℝ) ^ α + C_inf * N := add_le_add hdist_uRep hy₀_bdd
    _ ≤ C * N := by dsimp only [C]; nlinarith [mul_nonneg hC_hol.le hN_nn]

/-- **Interior `C^{0,α}` regularity on `B_{1/2}(0)`** for spatially dependent bounded measurable
potentials: for every `α ∈ (0, 1)`, there exists a constant `C > 0` depending only on `n` and `α`
such that for any local energy minimizer `u ∈ W^{1,2}(B_1(0))` of `σ(x, t)` with `|σ(x, t)| ≤ M`
(`M ≥ 0`), the precise representative `uRep` of `u` satisfies both the uniform `L^∞` bound and the
`α`-Hölder seminorm bound `≤ C (‖u‖_{L²(B_1(0))} + √M)` on `closedBall 0 (1 / 2)`. -/
theorem exists_holderOnWith_preciseRepresentative_ball_half
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : Euc → ℝ → ℝ} {M : ℝ},
        Measurable (Function.uncurry σ) → (∀ x t, |σ x t| ≤ M) → 0 ≤ M →
        ∀ {u : W1p volume (ballOpen (0 : Euc) 1) 2},
          IsLocalEnergyMinimizer σ u →
          let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
          (∀ x ∈ Metric.closedBall (0 : Euc) (1 / 2),
            |uRep x| ≤ C * (√(∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2) + √M)) ∧
          HolderOnWith
            (Real.toNNReal (C * (√(∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2) + √M)))
            ⟨α, hα0.le⟩ uRep (Metric.closedBall (0 : Euc) (1 / 2)) := by
  obtain ⟨C, hC, haux⟩ := exists_holderOnWith_preciseRepresentative_closedBall_aux (n := n)
    hα0 hα1
  have hsub : Metric.closedBall (0 : Euc) (1 / 2) ⊆ Metric.closedBall 0 (19 / 32) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  refine ⟨C, hC, fun {σ M} hσ_meas hσ_bdd hM {u} hu ↦ ?_⟩
  obtain ⟨hsup, hhol⟩ := haux hσ_meas hσ_bdd hM hu
  exact ⟨fun x hx ↦ hsup x (hsub hx), hhol.mono hsub⟩

/-- **Interior `C^{0,α}` regularity for autonomous potentials**: for every `α ∈ (0, 1)`, there
exists `C > 0` depending only on `n` and `α` such that for any local energy minimizer
`u ∈ W^{1,2}(B_1(0))` of a measurable autonomous potential `σ : ℝ → ℝ` with `|σ(t)| ≤ M`
(`M ≥ 0`), `u` agrees almost everywhere on `B_1(0)` with its precise representative `uRep`, and
`uRep` satisfies `|uRep(x)| ≤ C (‖u‖_{L²(B_1(0))} + √M)` and is `α`-Hölder with constant
`≤ C (‖u‖_{L²(B_1(0))} + √M)` on `closedBall 0 (1 / 2)`. -/
theorem exists_holderOnWith_preciseRepresentative_autonomous
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : ℝ → ℝ} {M : ℝ},
        Measurable σ → (∀ t, |σ t| ≤ M) → 0 ≤ M →
        ∀ {u : W1p volume (ballOpen (0 : Euc) 1) 2},
          IsLocalEnergyMinimizer (fun _ ↦ σ) u →
          let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
          W1p.value u =ᵐ[volume.restrict (Metric.ball (0 : Euc) 1)] uRep ∧
            (∀ x ∈ Metric.closedBall (0 : Euc) (1 / 2),
              |uRep x| ≤ C * (√(∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2) + √M)) ∧
            HolderOnWith
              (Real.toNNReal (C * (√(∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2) + √M)))
              ⟨α, hα0.le⟩ uRep (Metric.closedBall (0 : Euc) (1 / 2)) := by
  obtain ⟨C, hC, hgen⟩ := exists_holderOnWith_preciseRepresentative_ball_half (n := n) hα0 hα1
  refine ⟨C, hC, fun {σ _} hσ_meas hσ_bdd hM {u} hu ↦ ?_⟩
  have hmeas : Measurable (Function.uncurry (fun _ : Euc ↦ σ)) := hσ_meas.comp measurable_snd
  exact ⟨W1p.ae_eq_preciseRepresentative u, hgen hmeas (fun _ t ↦ hσ_bdd t) hM hu⟩

/-- **Local `C^{0,α}` regularity on compactly contained balls**: if `u ∈ W^{1,2}(Ω)` is a local
energy minimizer for a jointly measurable bounded potential `σ` and `B_{2R}(x₀) ⊆ Ω` (`R > 0`),
then `preciseRepresentative volume (W1p.value u)` is `α`-Hölder continuous on `closedBall x₀ R`
for every `α ∈ (0, 1)`. -/
theorem holderOnWith_preciseRepresentative_closedBall_of_ballOpen_le
    {Omega : Opens Euc} {σ : Euc → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    {u : W1p volume Omega 2} (hu : IsLocalEnergyMinimizer σ u)
    {x₀ : Euc} {R α : ℝ} (hR : 0 < R) (hball : ballOpen x₀ (2 * R) ≤ Omega)
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ K : ℝ≥0,
      HolderOnWith K ⟨α, hα0.le⟩
        (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u))
        (Metric.closedBall x₀ R) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hσ_bdd 0 0)
  let a : ℝ := 2 * R
  have ha : 0 < a := by positivity
  let w : W1p volume (ballOpen (0 : Euc) 1) 2 := rescaleW1p x₀ ha one_pos (W1p.restrictL hball u)
  let σw : Euc → ℝ → ℝ := fun y t ↦ (a / 1) ^ 2 * σ (x₀ + a • y) (1 * t)
  have hw_min : IsLocalEnergyMinimizer σw w :=
    isLocalEnergyMinimizer_rescaleW1p_restrictL x₀ ha one_pos hball hu
  have hσw_meas : Measurable (Function.uncurry σw) :=
    measurable_uncurry_scale0 hσ_meas x₀ ((a / 1) ^ 2) a 1
  have hσw_bdd : ∀ y t, |σw y t| ≤ a ^ 2 * M := fun y t ↦ by
    dsimp only [σw]; rw [div_one, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hσ_bdd _ _) (sq_nonneg _)
  obtain ⟨C, _, haux⟩ := exists_holderOnWith_preciseRepresentative_closedBall_aux (n := n)
    hα0 hα1
  obtain ⟨_, hw_hol⟩ := haux hσw_meas hσw_bdd (by positivity) hw_min
  let wRep : Euc → ℝ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value w)
  let Kw : ℝ≥0 := Real.toNNReal
    (C * (√(∫ y in Metric.ball (0 : Euc) 1, W1p.value w y ^ 2) + √(a ^ 2 * M)))
  change HolderOnWith Kw ⟨α, hα0.le⟩ wRep (Metric.closedBall (0 : Euc) (19 / 32)) at hw_hol
  let g : Euc → ℝ := fun z ↦ wRep ((-a⁻¹ • x₀) + a⁻¹ • z)
  let UR : Opens Euc := ballOpen x₀ ((19 / 16) * R)
  have hUR_le_Omega : UR ≤ Omega := (ballOpen_mono (by linarith)).trans hball
  have hmap_UR : MapsTo (fun z : Euc ↦ (-a⁻¹ • x₀) + a⁻¹ • z)
      (UR : Set Euc) (Metric.ball (0 : Euc) (19 / 32)) := by
    intro z hz
    simp only [UR, Metric.mem_ball, dist_eq_norm, sub_zero] at hz ⊢
    have hvec : (-a⁻¹ • x₀) + a⁻¹ • z = a⁻¹ • (z - x₀) :=
      (congrArg (· + a⁻¹ • z) (neg_smul a⁻¹ x₀)).trans
        ((neg_add_eq_sub (a⁻¹ • x₀) (a⁻¹ • z)).trans (smul_sub a⁻¹ z x₀).symm)
    rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le)]
    calc a⁻¹ * ‖z - x₀‖ < a⁻¹ * ((19 / 16) * R) := mul_lt_mul_of_pos_left hz (inv_pos.2 ha)
      _ = 19 / 32 := by dsimp only [a]; field_simp [hR.ne']; ring
  have hα_nn : (0 : ℝ≥0) < ⟨α, hα0.le⟩ := by exact_mod_cast hα0
  have hg_cont : ContinuousOn g (UR : Set Euc) :=
    (hw_hol.continuousOn hα_nn).comp
      ((continuous_const.add (continuous_id.const_smul a⁻¹)).continuousOn)
      fun z hz ↦ Metric.ball_subset_closedBall (hmap_UR hz)
  have hw_ae_u : (fun y : Euc ↦ W1p.value u (x₀ + a • y))
      =ᵐ[volume.restrict (Metric.ball (0 : Euc) 1)] wRep := by
    filter_upwards [value_rescaleW1p_ae x₀ ha one_pos (W1p.restrictL hball u),
      ae_affineMap_open x₀ ha (mapsTo_affineMap_ball x₀ ha) (W1p.value_restrictL_ae hball u),
      W1p.ae_eq_preciseRepresentative w] with y hy1 hy2 hy3
    change W1p.value w y = W1p.value (W1p.restrictL hball u) (x₀ + a • y) / 1 at hy1
    change W1p.value (W1p.restrictL hball u) (x₀ + a • y) = W1p.value u (x₀ + a • y) at hy2
    change W1p.value w y = wRep y at hy3
    rw [← hy3, hy1, hy2, div_one]
  have hu_ae_g : W1p.value u =ᵐ[volume.restrict (UR : Set Euc)] g := by
    have hmap_UR1 : MapsTo (fun z : Euc ↦ (-a⁻¹ • x₀) + a⁻¹ • z)
        (UR : Set Euc) (ballOpen (0 : Euc) 1 : Set Euc) :=
      fun z hz ↦ Metric.ball_subset_ball (by norm_num : (19 / 32 : ℝ) ≤ 1) (hmap_UR hz)
    filter_upwards [ae_affineMap_open (-a⁻¹ • x₀) (inv_pos.2 ha) hmap_UR1 hw_ae_u] with z hz
    change W1p.value u (x₀ + a • ((-a⁻¹ • x₀) + a⁻¹ • z)) = g z at hz
    have hcancel : x₀ + a • ((-a⁻¹ • x₀) + a⁻¹ • z) = z := by
      simp only [smul_add, neg_smul, smul_neg, smul_smul, mul_inv_cancel₀ ha.ne', one_smul,
        add_neg_cancel_left]
    rwa [hcancel] at hz
  have heq_UR : EqOn (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)) g
      (UR : Set Euc) :=
    eqOn_preciseRepresentative_of_continuousOn UR.isOpen
      ((W1p.hasWeakFDerivOn u).locallyIntegrableOn.mono_set
        (SetLike.coe_subset_coe.2 hUR_le_Omega))
      hu_ae_g hg_cont
  have hcb_sub_UR : Metric.closedBall x₀ R ⊆ (UR : Set Euc) :=
    Metric.closedBall_subset_ball (by linarith)
  refine ⟨Real.toNNReal ((Kw : ℝ) * (a⁻¹) ^ α), HolderOnWith.of_dist_le fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hmap_cb : ∀ z ∈ Metric.closedBall x₀ R,
      (-a⁻¹ • x₀) + a⁻¹ • z ∈ Metric.closedBall (0 : Euc) (19 / 32) :=
    fun z hz ↦ Metric.ball_subset_closedBall (hmap_UR (hcb_sub_UR hz))
  rw [heq_UR (hcb_sub_UR hz₁), heq_UR (hcb_sub_UR hz₂), Real.coe_toNNReal _ (by positivity)]
  have hd := hw_hol.dist_le (hmap_cb z₁ hz₁) (hmap_cb z₂ hz₂)
  have hdist_aff : dist ((-a⁻¹ • x₀) + a⁻¹ • z₁) ((-a⁻¹ • x₀) + a⁻¹ • z₂) =
      a⁻¹ * dist z₁ z₂ := by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 ha.le)]
  change dist (wRep ((-a⁻¹ • x₀) + a⁻¹ • z₁)) (wRep ((-a⁻¹ • x₀) + a⁻¹ • z₂)) ≤ _
  refine hd.trans_eq ?_
  change (Kw : ℝ) * dist ((-a⁻¹ • x₀) + a⁻¹ • z₁) ((-a⁻¹ • x₀) + a⁻¹ • z₂) ^ α =
    (Kw : ℝ) * (a⁻¹) ^ α * dist z₁ z₂ ^ α
  rw [hdist_aff, Real.mul_rpow (inv_nonneg.2 ha.le) dist_nonneg]
  ring

/-- **Interior continuity on arbitrary open domains**: for any open set `Ω ⊆ ℝ^{n + 1}` and any
local energy minimizer `u ∈ W^{1,2}(Ω)` of a jointly measurable bounded potential `σ`, the precise
representative `preciseRepresentative volume (W1p.value u)` is continuous on `Ω`. -/
theorem continuousOn_preciseRepresentative_of_isLocalEnergyMinimizer
    {Omega : Opens Euc} {σ : Euc → ℝ → ℝ} {M : ℝ}
    (hσ_meas : Measurable (Function.uncurry σ)) (hσ_bdd : ∀ x t, |σ x t| ≤ M)
    {u : W1p volume Omega 2} (hu : IsLocalEnergyMinimizer σ u) :
    ContinuousOn (TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u))
      (Omega : Set Euc) := by
  intro x₀ hx₀
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  have hR : 0 < r / 2 := half_pos hr
  have hball : ballOpen x₀ (2 * (r / 2)) ≤ Omega := by
    change Metric.ball x₀ (2 * (r / 2)) ⊆ (Omega : Set Euc)
    rwa [mul_div_cancel₀ r two_ne_zero]
  obtain ⟨K, hhol⟩ := holderOnWith_preciseRepresentative_closedBall_of_ballOpen_le
    hσ_meas hσ_bdd hu hR hball (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hhalf_nn : (0 : ℝ≥0) < ⟨1 / 2, by norm_num⟩ := by
    exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2)
  exact ((hhol.continuousOn hhalf_nn).continuousAt
    (Metric.closedBall_mem_nhds x₀ hR)).continuousWithinAt

/-- Non-vacuity witness: the zero minimizer for the zero potential on `B_1(0)` satisfies the
hypotheses and conclusion of `exists_holderOnWith_preciseRepresentative_autonomous` for every
`α ∈ (0, 1)`. -/
theorem isLocalEnergyMinimizer_zero_zero_satisfies_TwoPhaseHolder
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧
      let u0 : W1p volume (ballOpen (0 : Euc) 1) 2 := 0
      let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u0)
      HolderOnWith
        (Real.toNNReal (C * (√(∫ y in Metric.ball (0 : Euc) 1, W1p.value u0 y ^ 2) + √(0 : ℝ))))
        ⟨α, hα0.le⟩ uRep (Metric.closedBall (0 : Euc) (1 / 2)) := by
  obtain ⟨C, hC, hbound⟩ := exists_holderOnWith_preciseRepresentative_autonomous (n := n) hα0 hα1
  exact ⟨C, hC, (hbound (σ := fun _ ↦ (0 : ℝ)) (M := 0) measurable_const
    (fun _ ↦ by simp) le_rfl isLocalEnergyMinimizer_zero_zero).2.2⟩

/-- Non-degenerate witness: for any `c₀ : ℝ` and nonzero gradient vector `p ≠ 0` in `ℝ^{n + 1}`,
the nonconstant affine harmonic function `u(x) = c₀ + ⟪p, x⟫_ℝ` (`affineW1p`) is a local energy
minimizer for the zero potential on `B_1(0)` whose precise representative equals `c₀ + ⟪p, x⟫_ℝ`
everywhere on `closedBall 0 (1 / 2)`, is nonconstant there, and satisfies the conclusion of
`exists_holderOnWith_preciseRepresentative_autonomous` for every `α ∈ (0, 1)`. -/
theorem isLocalEnergyMinimizer_affineW1p_satisfies_TwoPhaseHolder
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (c₀ : ℝ) {p : Euc} (hp : p ≠ 0) :
    let u := affineW1p (ballOpen (0 : Euc) 1) (isBounded_ballOpen 0 1) c₀ p
    let uRep := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
    IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u ∧
      (∀ x ∈ Metric.closedBall (0 : Euc) (1 / 2), uRep x = c₀ + ⟪p, x⟫_ℝ) ∧
      (∃ x ∈ Metric.closedBall (0 : Euc) (1 / 2), uRep x ≠ uRep 0) ∧
      ∃ C : ℝ, 0 < C ∧
        W1p.value u =ᵐ[volume.restrict (Metric.ball (0 : Euc) 1)] uRep ∧
        (∀ x ∈ Metric.closedBall (0 : Euc) (1 / 2),
          |uRep x| ≤ C * (√(∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2) + √(0 : ℝ))) ∧
        HolderOnWith
          (Real.toNNReal (C * (√(∫ y in Metric.ball (0 : Euc) 1, W1p.value u y ^ 2) + √(0 : ℝ))))
          ⟨α, hα0.le⟩ uRep (Metric.closedBall (0 : Euc) (1 / 2)) := by
  intro u uRep
  have hu_min : IsLocalEnergyMinimizer (fun _ _ ↦ (0 : ℝ)) u := by
    refine (isLocalEnergyMinimizer_sub_affineW1p_iff (isBounded_ballOpen (0 : Euc) 1) (M := 0)
      measurable_const (fun _ _ ↦ by simp) c₀ p u).2 ?_
    rw [show u - affineW1p (ballOpen (0 : Euc) 1) (isBounded_ballOpen 0 1) c₀ p = 0 from
      sub_self u]
    exact isLocalEnergyMinimizer_zero_zero
  have huRep_ball : EqOn uRep (fun x ↦ c₀ + ⟪p, x⟫_ℝ) (Metric.ball (0 : Euc) 1) :=
    eqOn_preciseRepresentative_of_continuousOn Metric.isOpen_ball
      (W1p.hasWeakFDerivOn u).locallyIntegrableOn
      (value_affineW1p_ae (ballOpen (0 : Euc) 1) (isBounded_ballOpen 0 1) c₀ p)
      (continuous_const.add (innerSL ℝ p).continuous).continuousOn
  have hsub : Metric.closedBall (0 : Euc) (1 / 2) ⊆ Metric.ball (0 : Euc) 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have huRep_cb : ∀ x ∈ Metric.closedBall (0 : Euc) (1 / 2), uRep x = c₀ + ⟪p, x⟫_ℝ :=
    fun x hx ↦ huRep_ball (hsub hx)
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hx₁_mem : (4 * ‖p‖)⁻¹ • p ∈ Metric.closedBall (0 : Euc) (1 / 2) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 : (4 * ‖p‖)⁻¹ * ‖p‖ = 1 / 4 := by field_simp [hp_pos.ne']
    linarith
  have hx₁_ne : uRep ((4 * ‖p‖)⁻¹ • p) ≠ uRep 0 := by
    rw [huRep_cb _ hx₁_mem, huRep_cb 0 (Metric.mem_closedBall_self (by norm_num)),
      inner_zero_right, add_zero, inner_smul_right, real_inner_self_eq_norm_sq]
    have hpos : 0 < (4 * ‖p‖)⁻¹ * ‖p‖ ^ 2 := by positivity
    linarith
  obtain ⟨C, hC, hbound⟩ := exists_holderOnWith_preciseRepresentative_autonomous (n := n) hα0 hα1
  exact ⟨hu_min, huRep_cb, ⟨(4 * ‖p‖)⁻¹ • p, hx₁_mem, hx₁_ne⟩, C, hC,
    hbound (σ := fun _ ↦ (0 : ℝ)) (M := 0) measurable_const (fun _ ↦ by simp) le_rfl hu_min⟩

end MainTheorems

end Papers.arxiv_2508_14736

end
