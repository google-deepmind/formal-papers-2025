module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhun Gou, Nan-Jing Huang, Jian-Hao Kang,
   Jen-Chih Yao, "Nash Equilibria of Noncooperative/Mixed Differential Games with Density
   Constraints in Infinite Dimensions", arXiv:2508.07623 (v2), https://arxiv.org/abs/2508.07623.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07623.Examples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Stationary Dynamic Cournot Competition: Examples 3.2, 4.1, Remark 4.1, and Erratum 4

This module formalizes the stationary-drift and stationary-price-intercept dynamic Cournot
competition differential games (`Examples 3.2` and `4.1`), exact forward demand trajectories and
positivity bounds, explicit backward operators `Y(t)` and game operators `P`, `P^{\mathrm{MNE}}`,
`Q` in both `ς₁ ≠ 0` and `ς₁ = 0` regimes, coercivity, full potentiality, uniqueness,
negative definiteness for mixed equilibria, loss of strict definiteness at `ς₅ = 0` (`Remark 4.1`),
Erratum 4 on the unsubtracted exponential in `θ₁`, and intended-domain parameter witnesses,
formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_07623.cournotStationaryGame`, `Papers.arxiv_2508_07623.singleMarketOp`
- `Papers.arxiv_2508_07623.stateTrajectory_cournotStationaryGame_ne`,
  `Papers.arxiv_2508_07623.stateTrajectory_cournotStationaryGame_zero`,
  `Papers.arxiv_2508_07623.stateTrajectory_cournotStationaryGame_ae_pos`,
  `Papers.arxiv_2508_07623.cournotDynamicPrice_cournotStationaryGame_ae_pos`
- `Papers.arxiv_2508_07623.backwardOperator_cournotStationaryGame_ne`,
  `Papers.arxiv_2508_07623.backwardOperator_cournotStationaryGame_zero`,
  `Papers.arxiv_2508_07623.cournotTheta1`, `Papers.arxiv_2508_07623.cournotTheta2`,
  `Papers.arxiv_2508_07623.nneGameOperator_cournotStationaryGame_ne`,
  `Papers.arxiv_2508_07623.nneGameOperator_cournotStationaryGame_zero`,
  `Papers.arxiv_2508_07623.gamePayoffConst_cournotStationaryGame_ne`,
  `Papers.arxiv_2508_07623.gamePayoffConst_cournotStationaryGame_zero`,
  `Papers.arxiv_2508_07623.mneGameOperator_cournotStationaryGame_ne`,
  `Papers.arxiv_2508_07623.mneGameOperator_cournotStationaryGame_zero`
- `Papers.arxiv_2508_07623.isCoerciveOperator_cournotStationary_ne_of_nonneg`,
  `Papers.arxiv_2508_07623.isCoerciveOperator_cournotStationary_ne_of_neg`,
  `Papers.arxiv_2508_07623.isCoerciveOperator_cournotStationary_zero_of_nonneg`,
  `Papers.arxiv_2508_07623.isCoerciveOperator_cournotStationary_zero_of_neg`,
  `Papers.arxiv_2508_07623.isFullPotentialGame_cournotStationary_ne`,
  `Papers.arxiv_2508_07623.isFullPotentialGame_cournotStationary_zero`,
  `Papers.arxiv_2508_07623.existsUnique_isNNEVI_cournotStationary_ne`,
  `Papers.arxiv_2508_07623.existsUnique_isNNEVI_cournotStationary_zero`
- `Papers.arxiv_2508_07623.isNegativeDefiniteOperator_mne_cournotStationary_ne_of_nonpos`,
  `Papers.arxiv_2508_07623.isNegativeDefiniteOperator_mne_cournotStationary_ne_of_pos`,
  `Papers.arxiv_2508_07623.isNegativeDefiniteOperator_mne_cournotStationary_zero_of_nonpos`,
  `Papers.arxiv_2508_07623.isNegativeDefiniteOperator_mne_cournotStationary_zero_of_pos`
- `Papers.arxiv_2508_07623.nneSingleMarketOp_semidefinite_not_coercive_of_varsigma5_zero`,
  `Papers.arxiv_2508_07623.mneSingleMarketOp_semidefinite_not_negDef_of_varsigma5_zero`,
  `Papers.arxiv_2508_07623.cournotTheta1Paper`,
  `Papers.arxiv_2508_07623.not_isNegativeDefinite_cournot_paperTheta1`,
  `Papers.arxiv_2508_07623.cournot_example32_parameter_witness`,
  `Papers.arxiv_2508_07623.cournot_example41_parameter_witness`

## Source correspondence

Anchored to `Gou-2025_Cournot_game.tex` (`arXiv:2508.07623v2`):
- Example 3.2 (lines 788–839): stationary model, trajectories, positivity, `θ₁`/`θ₂`,
  coercivity, full potentiality, unique equilibrium, and parameter witness.
- Example 4.1 (lines 902–955): `P^{\mathrm{MNE}}`, negative definiteness, witness.
- Remark 4.1 (lines 957–967): semidefinite non-coercivity/non-neg-def at `ς₅ = 0`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal Real

namespace Papers.arxiv_2508_07623

/-! ### Section 1: Stationary Cournot Model and Single-Market Operator Lift -/

/-- Stationary-drift and stationary-price-intercept specialization (`s = 0`, constant `ς₀`, `ς₆`)
of `cournotDynamicGame` for Examples 3.2 and 4.1. -/
@[expose] noncomputable def cournotStationaryGame {a b T : ℝ} (hT : 0 ≤ T)
    (ς₁ ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b))
    (ξ : SpatialL2 a b) : DifferentialGame a b 0 T 1 :=
  cournotDynamicGame hT ς₁ ς₂ ς₃ ς₄ ς₅ (ContinuousMap.const _ ς₀) (ContinuousMap.const _ ς₆) ς₇ ξ

/-- Definitional unfolding of `cournotStationaryGame`. -/
theorem cournotStationaryGame_def {a b T : ℝ} (hT : 0 ≤ T)
    (ς₁ ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b))
    (ξ : SpatialL2 a b) :
    cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ =
      cournotDynamicGame hT ς₁ ς₂ ς₃ ς₄ ς₅
        (ContinuousMap.const _ ς₀) (ContinuousMap.const _ ς₆) ς₇ ξ := rfl

private lemma cournotStationaryGame_stateOp {a b T : ℝ} (hT : 0 ≤ T) (ς₁ ς₂ ς₃ ς₄ ς₅ : ℝ)
    (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b)
    (i : Fin 1) (t : Icc 0 T) :
    (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ).stateOp i t =
      ς₁ • ContinuousLinearMap.id ℝ (SpatialL2 a b) := rfl

private lemma cournotStationaryGame_controlOp {a b T : ℝ} (hT : 0 ≤ T) (ς₁ ς₂ ς₃ ς₄ ς₅ : ℝ)
    (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b)
    (i j : Fin 1) (t : Icc 0 T) :
    (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ).controlOp i j t =
      (-ς₂) • aggProdOp a b := rfl

private lemma cournotStationaryGame_drift {a b T : ℝ} (hT : 0 ≤ T) (ς₁ ς₂ ς₃ ς₄ ς₅ : ℝ)
    (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b)
    (i : Fin 1) (t : Icc 0 T) :
    (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ).drift i t = ς₀ := rfl

private lemma cournotStationaryGame_initDemand {a b T : ℝ} (hT : 0 ≤ T) (ς₁ ς₂ ς₃ ς₄ ς₅ : ℝ)
    (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) (i : Fin 1) :
    (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ).initDemand i = ξ := rfl

private lemma cournotStationaryGame_runningStatePayoff {a b T : ℝ} (hT : 0 ≤ T)
    (ς₁ ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b))
    (ξ : SpatialL2 a b) (i : Fin 1) (t : Icc 0 T) :
    (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ).runningStatePayoff i t =
      ς₃ • mulCoordOp a b := rfl

private lemma cournotStationaryGame_runningControlPayoff {a b T : ℝ} (hT : 0 ≤ T)
    (ς₁ ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b))
    (ξ : SpatialL2 a b) (i : Fin 1) (t : Icc 0 T) :
    (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ).runningControlPayoff i t =
      ς₄ • ((mulCoordOp a b).comp (aggProdOp a b)) + ς₅ • mulCoordOp a b := rfl

private lemma cournotStationaryGame_terminalPayoff {a b T : ℝ} (hT : 0 ≤ T)
    (ς₁ ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b))
    (ξ : SpatialL2 a b) (i : Fin 1) :
    (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ).terminalPayoff i = 0 := rfl

/-- Lift a single-market operator `L : SpatialL2 a b →L[ℝ] SpatialL2 a b` to
`MarketL2 a b 1 →L[ℝ] MarketL2 a b 1`. -/
@[expose] noncomputable def singleMarketOp {a b : ℝ} (L : SpatialL2 a b →L[ℝ] SpatialL2 a b) :
    MarketL2 a b 1 →L[ℝ] MarketL2 a b 1 :=
  ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 1 ↦ SpatialL2 a b)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun _ ↦
      L.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ SpatialL2 a b) 0))

/-- Definitional unfolding of `singleMarketOp`. -/
theorem singleMarketOp_def {a b : ℝ} (L : SpatialL2 a b →L[ℝ] SpatialL2 a b) :
    singleMarketOp L =
      ((PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin 1 ↦ SpatialL2 a b)).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi fun _ ↦
          L.comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ SpatialL2 a b) 0)) := rfl

@[simp, grind =]
theorem singleMarketOp_apply {a b : ℝ} (L : SpatialL2 a b →L[ℝ] SpatialL2 a b)
    (u : MarketL2 a b 1) (i : Fin 1) : singleMarketOp L u i = L (u 0) := rfl

theorem singleMarketOp_smul {a b : ℝ} (c : ℝ) (L : SpatialL2 a b →L[ℝ] SpatialL2 a b) :
    singleMarketOp (c • L) = c • singleMarketOp L := by
  refine ContinuousLinearMap.ext fun u ↦ PiLp.ext fun i ↦ ?_; simp

theorem inner_singleMarketOp {a b : ℝ} (L : SpatialL2 a b →L[ℝ] SpatialL2 a b)
    (Z : MarketL2 a b 1) : ⟪singleMarketOp L Z, Z⟫ = ⟪L (Z 0), Z 0⟫ := by
  rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]; rfl

theorem isSelfAdjoint_singleMarketOp {a b : ℝ} {L : SpatialL2 a b →L[ℝ] SpatialL2 a b}
    (hL : IsSelfAdjoint L) :
    ∀ x y : MarketL2 a b 1, ⟪singleMarketOp L x, y⟫ = ⟪x, singleMarketOp L y⟫ := by
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_singleton]
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hL (x 0) (y 0)

theorem norm_singleMarket_sq {a b : ℝ} (Z : MarketL2 a b 1) : ‖Z‖ ^ 2 = ‖Z 0‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Finset.sum_singleton]; rfl

private lemma iccIntegral_smul_const {s T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hsT : s ≤ T) (f : ℝ → ℝ) (hf : Continuous f) (v : E) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Icc s T) (ht₂ : t₂ ∈ Icc s T) :
    iccIntegral hsT ⟨fun t ↦ f t • v, (hf.comp continuous_subtype_val).smul continuous_const⟩
      t₁ t₂ = (∫ τ in t₁..t₂, f τ) • v := by
  rw [iccIntegral_def]
  have heq : (fun τ : ℝ ↦ iccExtend hsT
      (⟨fun t ↦ f t • v, (hf.comp continuous_subtype_val).smul continuous_const⟩ :
        C(Icc s T, E)) τ) = fun τ ↦ f (projIcc s T hsT τ) • v := rfl
  rw [heq]
  have hcongr : ∫ τ in t₁..t₂, f (projIcc s T hsT τ) • v = ∫ τ in t₁..t₂, f τ • v :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [projIcc_of_mem hsT (uIcc_subset_Icc ht₁ ht₂ hτ)]
  rw [hcongr, intervalIntegral.integral_smul_const]

/-! ### Section 2: Exact State Trajectories and Demand & Price Positivity -/

/-- Exact forward demand trajectory in `cournotStationaryGame` when `ς₁ ≠ 0`. -/
theorem stateTrajectory_cournotStationaryGame_ne {a b T : ℝ} (hT : 0 ≤ T)
    {ς₁ : ℝ} (hς₁ : ς₁ ≠ 0) (ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ : SpatialL2 a b)
    (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ u : SpatialL2 a b) (t : Icc 0 T) :
    stateTrajectory (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT
        (WithLp.toLp 2 fun _ ↦ u) 0 t =
      Real.exp (ς₁ * t) • ξ +
        ((Real.exp (ς₁ * t) - 1) / ς₁) • (ς₀ - ς₂ • aggProdOp a b u) := by
  let G := cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ
  let uProf : MarketL2 a b 1 := WithLp.toLp 2 fun _ ↦ u
  let c : SpatialL2 a b := ς₀ - ς₂ • aggProdOp a b u
  let X : C(Icc 0 T, SpatialL2 a b) :=
    ⟨fun τ ↦ Real.exp (ς₁ * τ) • ξ + ((Real.exp (ς₁ * τ) - 1) / ς₁) • c, by fun_prop⟩
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have hteq : t = ⟨0, left_mem_Icc.mpr le_rfl⟩ := Subtype.ext (le_antisymm t.2.2 t.2.1)
    rw [hteq, stateTrajectory_init, cournotStationaryGame_initDemand]; simp
  · have hX_eq : X = stateTrajectory G hT uProf 0 := by
      refine eq_stateTrajectory_of_isStateTrajectory ?_
      rw [isStateTrajectory_iff_hasDerivWithinAt G hT_pos uProf 0 X]
      refine ⟨by simp [X, G, cournotStationaryGame_initDemand], fun τ ↦ ?_⟩
      let φ : ℝ → SpatialL2 a b :=
        fun r ↦ Real.exp (ς₁ * r) • ξ + ((Real.exp (ς₁ * r) - 1) / ς₁) • c
      have hd_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (ς₁ * r))
          (Real.exp (ς₁ * (τ : ℝ)) * (ς₁ * 1)) τ := ((hasDerivAt_id (τ : ℝ)).const_mul ς₁).exp
      have hd_eq : (Real.exp (ς₁ * (τ : ℝ)) * (ς₁ * 1)) • ξ +
          ((Real.exp (ς₁ * (τ : ℝ)) * (ς₁ * 1)) / ς₁) • c = stateDriftCurve G uProf 0 X τ := by
        simp only [stateDriftCurve_apply, G, cournotStationaryGame_stateOp,
          cournotStationaryGame_controlOp, cournotStationaryGame_drift, smul_apply,
          ContinuousLinearMap.id_apply, Finset.univ_unique, Finset.sum_singleton, X,
          ContinuousMap.coe_mk, uProf, c]
        have hcoef1 : Real.exp (ς₁ * (τ : ℝ)) * (ς₁ * 1) = ς₁ * Real.exp (ς₁ * (τ : ℝ)) := by ring
        have hcoef2 : (ς₁ * Real.exp (ς₁ * (τ : ℝ))) / ς₁ =
            ς₁ * ((Real.exp (ς₁ * (τ : ℝ)) - 1) / ς₁) + 1 := by field_simp [hς₁]; ring
        rw [hcoef1, hcoef2, smul_add, smul_smul, smul_smul, add_smul, one_smul, smul_sub, neg_smul]
        abel
      have hd_within : HasDerivWithinAt φ (stateDriftCurve G uProf 0 X τ) (Icc 0 T) τ := by
        rw [← hd_eq]; exact ((hd_exp.smul_const ξ).add
          (((hd_exp.sub_const 1).div_const ς₁).smul_const c)).hasDerivWithinAt
      exact hd_within.congr (fun r hr ↦ iccExtend_of_mem hT X hr) (iccExtend_coe hT X τ)
    exact congrArg (fun f : C(Icc 0 T, SpatialL2 a b) ↦ f t) hX_eq.symm

/-- Exact forward demand trajectory in `cournotStationaryGame` when `ς₁ = 0`. -/
theorem stateTrajectory_cournotStationaryGame_zero {a b T : ℝ} (hT : 0 ≤ T)
    (ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ : SpatialL2 a b)
    (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ u : SpatialL2 a b) (t : Icc 0 T) :
    stateTrajectory (cournotStationaryGame hT 0 ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT
        (WithLp.toLp 2 fun _ ↦ u) 0 t =
      ξ + (t : ℝ) • (ς₀ - ς₂ • aggProdOp a b u) := by
  let G := cournotStationaryGame hT 0 ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ
  let uProf : MarketL2 a b 1 := WithLp.toLp 2 fun _ ↦ u
  let c : SpatialL2 a b := ς₀ - ς₂ • aggProdOp a b u
  let X : C(Icc 0 T, SpatialL2 a b) := ⟨fun τ ↦ ξ + (τ : ℝ) • c, by fun_prop⟩
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have hteq : t = ⟨0, left_mem_Icc.mpr le_rfl⟩ := Subtype.ext (le_antisymm t.2.2 t.2.1)
    rw [hteq, stateTrajectory_init, cournotStationaryGame_initDemand]; simp
  · have hX_eq : X = stateTrajectory G hT uProf 0 := by
      refine eq_stateTrajectory_of_isStateTrajectory ?_
      rw [isStateTrajectory_iff_hasDerivWithinAt G hT_pos uProf 0 X]
      refine ⟨by simp [X, G, cournotStationaryGame_initDemand], fun τ ↦ ?_⟩
      let φ : ℝ → SpatialL2 a b := fun r ↦ ξ + r • c
      have hd : HasDerivAt φ ((1 : ℝ) • c) τ :=
        ((hasDerivAt_id (τ : ℝ)).smul_const c).const_add ξ
      have hd_eq : (1 : ℝ) • c = stateDriftCurve G uProf 0 X τ := by
        simp only [stateDriftCurve_apply, G, cournotStationaryGame_stateOp,
          cournotStationaryGame_controlOp, cournotStationaryGame_drift, smul_apply, zero_apply,
          zero_smul, Finset.univ_unique, Finset.sum_singleton, uProf, c, one_smul]
        rw [neg_smul]; abel
      have hd_within : HasDerivWithinAt φ (stateDriftCurve G uProf 0 X τ) (Icc 0 T) τ := by
        rw [← hd_eq]; exact hd.hasDerivWithinAt
      exact hd_within.congr (fun r hr ↦ iccExtend_of_mem hT X hr) (iccExtend_coe hT X τ)
    exact congrArg (fun f : C(Icc 0 T, SpatialL2 a b) ↦ f t) hX_eq.symm

private lemma exp_sub_one_div_nonneg {ς₁ t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (Real.exp (ς₁ * t) - 1) / ς₁ := by
  rcases lt_trichotomy ς₁ 0 with hneg | rfl | hpos
  · exact div_nonneg_of_nonpos
      (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le ht))) hneg.le
  · simp
  · exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hpos.le ht))) hpos.le

/-- Positivity of the demand state `X(t, x) > 0` for all `t ∈ [0, T]` and a.e. `x ∈ [a, b]`. -/
theorem stateTrajectory_cournotStationaryGame_ae_pos {a b T : ℝ} (hT : 0 ≤ T)
    (ς₁ : ℝ) {ς₂ : ℝ} (hς₂ : 0 ≤ ς₂) (ς₃ ς₄ ς₅ : ℝ) {ς₀ ς₆ : SpatialL2 a b}
    (ς₇ : C(Icc 0 T, SpatialL2 a b)) {ξ u : SpatialL2 a b}
    (hξ : ∀ᵐ x ∂spatialMeasure a b, 0 < ξ x)
    (hς₀ : ∀ᵐ x ∂spatialMeasure a b, ς₂ * b < ς₀ x)
    (hu : u ∈ admissibleDensitySet a b) (t : Icc 0 T) :
    ∀ᵐ x ∂spatialMeasure a b,
      0 < stateTrajectory (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT
        (WithLp.toLp 2 fun _ ↦ u) 0 t x := by
  have hub : aggProdScalar a b u ≤ b := (aggProdScalar_mem_Icc hu).2
  have hc_pos : ∀ᵐ x ∂spatialMeasure a b, 0 < (ς₀ - ς₂ • aggProdOp a b u) x := by
    rw [aggProdOp_apply]
    filter_upwards [hς₀, Lp.coeFn_sub ς₀ (ς₂ • constL2 a b (aggProdScalar a b u)),
      Lp.coeFn_smul ς₂ (constL2 a b (aggProdScalar a b u)),
      coeFn_constL2 a b (aggProdScalar a b u)] with x hx0 hsub hsmul hconst
    have h2 : (ς₂ • constL2 a b (aggProdScalar a b u) : SpatialL2 a b) x =
        ς₂ * constL2 a b (aggProdScalar a b u) x := hsmul
    rw [hsub, Pi.sub_apply, h2, hconst]; nlinarith
  by_cases hς₁ : ς₁ = 0
  · subst hς₁; rw [stateTrajectory_cournotStationaryGame_zero]
    filter_upwards [hξ, hc_pos, Lp.coeFn_add ξ ((t : ℝ) • (ς₀ - ς₂ • aggProdOp a b u)),
      Lp.coeFn_smul (t : ℝ) (ς₀ - ς₂ • aggProdOp a b u)] with x hxξ hxc hadd hsmul
    have h2 : ((t : ℝ) • (ς₀ - ς₂ • aggProdOp a b u) : SpatialL2 a b) x =
        (t : ℝ) * (ς₀ - ς₂ • aggProdOp a b u) x := hsmul
    rw [hadd, Pi.add_apply, h2]; nlinarith [t.2.1]
  · rw [stateTrajectory_cournotStationaryGame_ne hT hς₁]
    have hcoef := exp_sub_one_div_nonneg (ς₁ := ς₁) t.2.1
    filter_upwards [hξ, hc_pos,
      Lp.coeFn_add (Real.exp (ς₁ * t) • ξ)
        (((Real.exp (ς₁ * t) - 1) / ς₁) • (ς₀ - ς₂ • aggProdOp a b u)),
      Lp.coeFn_smul (Real.exp (ς₁ * t)) ξ,
      Lp.coeFn_smul ((Real.exp (ς₁ * t) - 1) / ς₁) (ς₀ - ς₂ • aggProdOp a b u)] with
      x hxξ hxc hadd hsm1 hsm2
    have h2 : (Real.exp (ς₁ * t) • ξ : SpatialL2 a b) x = Real.exp (ς₁ * t) * ξ x := hsm1
    have h3 : (((Real.exp (ς₁ * t) - 1) / ς₁) • (ς₀ - ς₂ • aggProdOp a b u) :
        SpatialL2 a b) x = ((Real.exp (ς₁ * t) - 1) / ς₁) * (ς₀ - ς₂ • aggProdOp a b u) x := hsm2
    rw [hadd, Pi.add_apply, h2, h3]; nlinarith [Real.exp_pos (ς₁ * t)]

/-- Positivity of the linear inverse-demand price `p(t, x) > 0` for all `t ∈ [0, T]` and a.e.
`x ∈ [a, b]` (`Example 3.2`). -/
theorem cournotDynamicPrice_cournotStationaryGame_ae_pos {a b T : ℝ} (hT : 0 ≤ T)
    (ς₁ : ℝ) {ς₂ ς₃ ς₄ ς₅ : ℝ} (hς₂ : 0 ≤ ς₂) (hς₃ : 0 ≤ ς₃) (hς₄ : ς₄ ≤ 0) (hς₅ : 0 ≤ ς₅)
    {ς₀ ς₆ : SpatialL2 a b} (ς₇ : C(Icc 0 T, SpatialL2 a b)) {ξ u : SpatialL2 a b}
    (hξ : ∀ᵐ x ∂spatialMeasure a b, 0 < ξ x)
    (hς₀ : ∀ᵐ x ∂spatialMeasure a b, ς₂ * b < ς₀ x)
    (hς₆ : ∀ᵐ x ∂spatialMeasure a b, -ς₄ * b < ς₆ x)
    (hu : u ∈ admissibleDensitySet a b) (t : Icc 0 T) :
    ∀ᵐ x ∂spatialMeasure a b,
      0 < cournotDynamicPrice hT ς₁ ς₂ ς₃ ς₄ ς₅
        (ContinuousMap.const _ ς₀) (ContinuousMap.const _ ς₆) ς₇ ξ u t x := by
  let X := stateTrajectory (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT
    (WithLp.toLp 2 fun _ ↦ u) 0 t
  have hX_pos := stateTrajectory_cournotStationaryGame_ae_pos hT ς₁ hς₂ ς₃ ς₄ ς₅
    (ς₆ := ς₆) ς₇ hξ hς₀ hu t
  have hub : aggProdScalar a b u ≤ b := (aggProdScalar_mem_Icc hu).2
  rw [cournotDynamicPrice_def, aggProdOp_apply]
  filter_upwards [hX_pos, hς₆, admissibleDensitySet_ae_nonneg hu,
    Lp.coeFn_add (ς₃ • X + ς₄ • constL2 a b (aggProdScalar a b u) + ς₅ • u) ς₆,
    Lp.coeFn_add (ς₃ • X + ς₄ • constL2 a b (aggProdScalar a b u)) (ς₅ • u),
    Lp.coeFn_add (ς₃ • X) (ς₄ • constL2 a b (aggProdScalar a b u)),
    Lp.coeFn_smul ς₃ X, Lp.coeFn_smul ς₄ (constL2 a b (aggProdScalar a b u)), Lp.coeFn_smul ς₅ u,
    coeFn_constL2 a b (aggProdScalar a b u)] with
    x hxX hx6 hxu hadd1 hadd2 hadd3 hsm1 hsm2 hsm3 hconst
  change 0 < (ς₃ • X + ς₄ • constL2 a b (aggProdScalar a b u) + ς₅ • u + ς₆ : SpatialL2 a b) x
  have h4 : (ς₃ • X : SpatialL2 a b) x = ς₃ * X x := hsm1
  have h5 : (ς₄ • constL2 a b (aggProdScalar a b u) : SpatialL2 a b) x =
      ς₄ * constL2 a b (aggProdScalar a b u) x := hsm2
  have h6 : (ς₅ • u : SpatialL2 a b) x = ς₅ * u x := hsm3
  rw [hadd1, Pi.add_apply, hadd2, Pi.add_apply, hadd3, Pi.add_apply, h4, h5, h6, hconst]; nlinarith

/-! ### Section 3: Backward Operator `Y(t)` and Game Operators `P`, `Q`, `P^{\mathrm{MNE}}` -/

/-- Exact backward operator `Y(t)` for `cournotStationaryGame` when `ς₁ ≠ 0` (Case I). -/
theorem backwardOperator_cournotStationaryGame_ne {a b T : ℝ} (hT : 0 ≤ T)
    {ς₁ : ℝ} (hς₁ : ς₁ ≠ 0) (ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ : SpatialL2 a b)
    (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    backwardOperator (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT 0 =
      ⟨fun t ↦ ((ς₃ / ς₁) * (Real.exp (ς₁ * (T - t)) - 1)) • mulCoordOp a b, by fun_prop⟩ := by
  let G := cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ
  symm; refine eq_backwardOperator_of_isBackwardStrongSolution ?_
  rw [isBackwardStrongSolution_iff_iccIntegral]; intro t
  let f : ℝ → ℝ := fun τ ↦ ς₃ * Real.exp (ς₁ * (T - τ))
  have hdrift : backwardDriftCurve G 0
      ⟨fun τ ↦ ((ς₃ / ς₁) * (Real.exp (ς₁ * (T - τ)) - 1)) • mulCoordOp a b, by fun_prop⟩ =
      ⟨fun τ ↦ f τ • mulCoordOp a b, by fun_prop⟩ := by
    refine ContinuousMap.ext fun τ ↦ ContinuousLinearMap.ext fun η ↦ ?_
    simp only [backwardDriftCurve_apply, G, cournotStationaryGame_runningStatePayoff,
      cournotStationaryGame_stateOp, ContinuousMap.coe_mk, add_apply,
      ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul, f]
    have hcoef : ς₃ + ς₁ * ((ς₃ / ς₁) * (Real.exp (ς₁ * (T - τ)) - 1)) =
        ς₃ * Real.exp (ς₁ * (T - τ)) := by field_simp [hς₁]; ring
    rw [smul_smul, ← add_smul, hcoef]
  rw [hdrift, iccIntegral_smul_const hT f (by fun_prop) _ t.2 (right_mem_Icc.mpr hT)]
  have hprim : ∀ τ ∈ uIcc (t : ℝ) T,
      HasDerivAt (fun r : ℝ ↦ -(ς₃ / ς₁) * Real.exp (ς₁ * (T - r))) (f τ) τ := by
    intro τ _
    have hd1 : HasDerivAt (fun r : ℝ ↦ ς₁ * (T - r)) (ς₁ * (0 - 1)) τ :=
      ((hasDerivAt_const τ T).sub (hasDerivAt_id τ)).const_mul ς₁
    have hd := (hd1.exp).const_mul (-(ς₃ / ς₁))
    have hval : -(ς₃ / ς₁) * (Real.exp (ς₁ * (T - τ)) * (ς₁ * (0 - 1))) = f τ := by
      dsimp only [f]; field_simp [hς₁]; ring
    rwa [hval] at hd
  have hint : (∫ τ in (t : ℝ)..T, f τ) = (ς₃ / ς₁) * (Real.exp (ς₁ * (T - t)) - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      ((by fun_prop : Continuous f).intervalIntegrable (t : ℝ) T)]
    simp only [sub_self, mul_zero, Real.exp_zero]; ring
  rw [hint]; simp [cournotStationaryGame_terminalPayoff]

/-- Exact backward operator `Y(t)` for `cournotStationaryGame` when `ς₁ = 0` (Case II). -/
theorem backwardOperator_cournotStationaryGame_zero {a b T : ℝ} (hT : 0 ≤ T)
    (ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ : SpatialL2 a b)
    (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    backwardOperator (cournotStationaryGame hT 0 ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT 0 =
      ⟨fun t ↦ (ς₃ * (T - t)) • mulCoordOp a b, by fun_prop⟩ := by
  let G := cournotStationaryGame hT 0 ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ
  symm; refine eq_backwardOperator_of_isBackwardStrongSolution ?_
  rw [isBackwardStrongSolution_iff_iccIntegral]; intro t
  have hdrift : backwardDriftCurve G 0 ⟨fun τ ↦ (ς₃ * (T - τ)) • mulCoordOp a b, by fun_prop⟩ =
      ContinuousMap.const _ (ς₃ • mulCoordOp a b) := by
    refine ContinuousMap.ext fun τ ↦ ?_
    simp [backwardDriftCurve_apply, G, cournotStationaryGame_runningStatePayoff,
      cournotStationaryGame_stateOp]
  rw [hdrift, iccIntegral_const, smul_smul, mul_comm (T - ↑t) ς₃]
  simp [cournotStationaryGame_terminalPayoff]

/-- Repaired scalar interaction coefficient `θ₁` in Examples 3.2 and 4.1 for `ς₁ ≠ 0`,
correcting the printed `e^{ς₁ T}` term to `e^{ς₁ T} - 1`. -/
@[expose] noncomputable def cournotTheta1 (ς₁ ς₂ ς₃ ς₄ T : ℝ) : ℝ :=
  (ς₂ * ς₃ / ς₁ + ς₄) * T - (ς₂ * ς₃ / ς₁ ^ 2) * (Real.exp (ς₁ * T) - 1)

/-- Definitional unfolding of `cournotTheta1`. -/
theorem cournotTheta1_def (ς₁ ς₂ ς₃ ς₄ T : ℝ) :
    cournotTheta1 ς₁ ς₂ ς₃ ς₄ T =
      (ς₂ * ς₃ / ς₁ + ς₄) * T - (ς₂ * ς₃ / ς₁ ^ 2) * (Real.exp (ς₁ * T) - 1) := rfl

/-- Scalar interaction coefficient `θ₂` in Examples 3.2 and 4.1 for `ς₁ = 0`. -/
@[expose] noncomputable def cournotTheta2 (ς₂ ς₃ ς₄ T : ℝ) : ℝ :=
  ς₄ * T - (ς₂ * ς₃ / 2) * T ^ 2

/-- Definitional unfolding of `cournotTheta2`. -/
theorem cournotTheta2_def (ς₂ ς₃ ς₄ T : ℝ) :
    cournotTheta2 ς₂ ς₃ ς₄ T = ς₄ * T - (ς₂ * ς₃ / 2) * T ^ 2 := rfl

private lemma integral_exp_sub_one_div_zero_to_T {ς₁ ς₃ T : ℝ} (hς₁ : ς₁ ≠ 0) :
    (∫ τ in (0 : ℝ)..T, (ς₃ / ς₁) * (Real.exp (ς₁ * (T - τ)) - 1)) =
      (ς₃ / ς₁ ^ 2) * (Real.exp (ς₁ * T) - 1) - (ς₃ / ς₁) * T := by
  let f : ℝ → ℝ := fun τ ↦ (ς₃ / ς₁) * (Real.exp (ς₁ * (T - τ)) - 1)
  have hprim : ∀ τ ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun r : ℝ ↦ (ς₃ / ς₁) * (-Real.exp (ς₁ * (T - r)) / ς₁ - r)) (f τ) τ := by
    intro τ _
    have hd1 : HasDerivAt (fun r : ℝ ↦ ς₁ * (T - r)) (ς₁ * (0 - 1)) τ :=
      ((hasDerivAt_const τ T).sub (hasDerivAt_id τ)).const_mul ς₁
    have hd2 := (((hd1.exp).neg.div_const ς₁).sub (hasDerivAt_id τ)).const_mul (ς₃ / ς₁)
    have hval : (ς₃ / ς₁) * (-(Real.exp (ς₁ * (T - τ)) * (ς₁ * (0 - 1))) / ς₁ - 1) = f τ := by
      dsimp only [f]; field_simp [hς₁]; ring
    rwa [hval] at hd2
  change (∫ τ in (0 : ℝ)..T, f τ) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    ((by fun_prop : Continuous f).intervalIntegrable 0 T)]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]; field_simp [hς₁]; ring

private lemma integral_mul_sub_zero_to_T (ς₃ T : ℝ) :
    (∫ τ in (0 : ℝ)..T, ς₃ * (T - τ)) = (ς₃ / 2) * T ^ 2 := by
  let f : ℝ → ℝ := fun τ ↦ ς₃ * (T - τ)
  have hprim : ∀ τ ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun r : ℝ ↦ -(ς₃ / 2) * (T - r) ^ 2) (f τ) τ := by
    intro τ _
    have hd : HasDerivAt (fun r : ℝ ↦ -(ς₃ / 2) * (T - r) ^ 2)
        (-(ς₃ / 2) * ((2 : ℝ) * (T - τ) ^ (2 - 1) * (0 - 1))) τ :=
      (((hasDerivAt_const τ T).sub (hasDerivAt_id τ)).fun_pow 2).const_mul (-(ς₃ / 2))
    have hval : -(ς₃ / 2) * ((2 : ℝ) * (T - τ) ^ (2 - 1) * (0 - 1)) = f τ := by dsimp only [f]; ring
    rwa [hval] at hd
  change (∫ τ in (0 : ℝ)..T, f τ) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    ((by fun_prop : Continuous f).intervalIntegrable 0 T)]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero]
  ring

/-- Exact formula `P = θ₁ W₁ F + ς₅ T W₁` for `nneGameOperator` in Case (I) (`ς₁ ≠ 0`). -/
theorem nneGameOperator_cournotStationaryGame_ne {a b T : ℝ} (hT : 0 ≤ T)
    {ς₁ : ℝ} (hς₁ : ς₁ ≠ 0) (ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ : SpatialL2 a b)
    (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    nneGameOperator (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT =
      singleMarketOp
        ((cournotTheta1 ς₁ ς₂ ς₃ ς₄ T) • ((mulCoordOp a b).comp (aggProdOp a b)) +
          (ς₅ * T) • mulCoordOp a b) := by
  let G := cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ
  refine ContinuousLinearMap.ext fun u ↦ PiLp.ext fun i ↦ ?_; fin_cases i
  rw [nneGameOperator_apply_coord, Finset.univ_unique, Finset.sum_singleton, singleMarketOp_apply]
  have hi0 : ((fun i : Fin 1 ↦ i) ⟨0, Nat.le_refl 1⟩) = 0 := rfl; simp only [hi0]
  have hbw := backwardOperator_cournotStationaryGame_ne hT hς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ
  have hB :
      (⟨fun t ↦ backwardOperator G hT 0 t (G.controlOp 0 default t (u default)), by fun_prop⟩ :
        C(Icc 0 T, SpatialL2 a b)) =
      ⟨fun t ↦ ((ς₃ / ς₁) * (Real.exp (ς₁ * (T - t)) - 1)) •
        ((-ς₂) • ((mulCoordOp a b).comp (aggProdOp a b)) (u 0)), by fun_prop⟩ := by
    rw [hbw]; refine ContinuousMap.ext fun t ↦ ?_
    simp only [ContinuousMap.coe_mk, G, cournotStationaryGame_controlOp, smul_apply,
      ContinuousLinearMap.comp_apply, map_smul]
    rw [smul_smul, mul_comm, ← smul_smul]; rfl
  have hF :
      (⟨fun t ↦ G.runningControlPayoff 0 t (u 0), by fun_prop⟩ : C(Icc 0 T, SpatialL2 a b)) =
      ContinuousMap.const _ ((ς₄ • ((mulCoordOp a b).comp (aggProdOp a b)) +
        ς₅ • mulCoordOp a b) (u 0)) := by
    refine ContinuousMap.ext fun _ ↦ ?_
    simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, G,
      cournotStationaryGame_runningControlPayoff]
  rw [hB, hF, iccIntegral_const,
    iccIntegral_smul_const hT (fun t ↦ (ς₃ / ς₁) * (Real.exp (ς₁ * (T - t)) - 1))
      (by fun_prop) _ (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT),
    integral_exp_sub_one_div_zero_to_T hς₁, cournotTheta1_def]
  simp only [sub_zero, add_apply, smul_apply]; rw [smul_add, smul_smul, smul_smul]
  have hcoef : ((ς₃ / ς₁ ^ 2) * (Real.exp (ς₁ * T) - 1) - (ς₃ / ς₁) * T) * -ς₂ + T * ς₄ =
      (ς₂ * ς₃ / ς₁ + ς₄) * T - (ς₂ * ς₃ / ς₁ ^ 2) * (Real.exp (ς₁ * T) - 1) := by ring
  rw [← add_assoc, ← add_smul, hcoef, smul_smul, mul_comm T ς₅]

/-- Exact formula `P = θ₂ W₁ F + ς₅ T W₁` for `nneGameOperator` in Case (II) (`ς₁ = 0`). -/
theorem nneGameOperator_cournotStationaryGame_zero {a b T : ℝ} (hT : 0 ≤ T)
    (ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ : SpatialL2 a b)
    (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    nneGameOperator (cournotStationaryGame hT 0 ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT =
      singleMarketOp
        ((cournotTheta2 ς₂ ς₃ ς₄ T) • ((mulCoordOp a b).comp (aggProdOp a b)) +
          (ς₅ * T) • mulCoordOp a b) := by
  let G := cournotStationaryGame hT 0 ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ
  refine ContinuousLinearMap.ext fun u ↦ PiLp.ext fun i ↦ ?_; fin_cases i
  rw [nneGameOperator_apply_coord, Finset.univ_unique, Finset.sum_singleton, singleMarketOp_apply]
  have hi0 : ((fun i : Fin 1 ↦ i) ⟨0, Nat.le_refl 1⟩) = 0 := rfl; simp only [hi0]
  have hbw := backwardOperator_cournotStationaryGame_zero hT ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ
  have hB :
      (⟨fun t ↦ backwardOperator G hT 0 t (G.controlOp 0 default t (u default)), by fun_prop⟩ :
        C(Icc 0 T, SpatialL2 a b)) =
      ⟨fun t ↦ (ς₃ * (T - t)) •
        ((-ς₂) • ((mulCoordOp a b).comp (aggProdOp a b)) (u 0)), by fun_prop⟩ := by
    rw [hbw]; refine ContinuousMap.ext fun t ↦ ?_
    simp only [ContinuousMap.coe_mk, G, cournotStationaryGame_controlOp, smul_apply,
      ContinuousLinearMap.comp_apply, map_smul]
    rw [smul_smul, mul_comm, ← smul_smul]; rfl
  have hF :
      (⟨fun t ↦ G.runningControlPayoff 0 t (u 0), by fun_prop⟩ : C(Icc 0 T, SpatialL2 a b)) =
      ContinuousMap.const _ ((ς₄ • ((mulCoordOp a b).comp (aggProdOp a b)) +
        ς₅ • mulCoordOp a b) (u 0)) := by
    refine ContinuousMap.ext fun _ ↦ ?_
    simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, G,
      cournotStationaryGame_runningControlPayoff]
  rw [hB, hF, iccIntegral_const,
    iccIntegral_smul_const hT (fun t ↦ ς₃ * (T - t))
      (by fun_prop) _ (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT),
    integral_mul_sub_zero_to_T, cournotTheta2_def]
  simp only [sub_zero, add_apply, smul_apply]; rw [smul_add, smul_smul, smul_smul]
  have hcoef : ς₃ / 2 * T ^ 2 * -ς₂ + T * ς₄ = ς₄ * T - ς₂ * ς₃ / 2 * T ^ 2 := by ring
  rw [← add_assoc, ← add_smul, hcoef, smul_smul, mul_comm T ς₅]

/-- Exact constant payoff vector `Q` for `cournotStationaryGame` when `ς₁ ≠ 0` (Case I). -/
theorem gamePayoffConst_cournotStationaryGame_ne {a b T : ℝ} (hT : 0 ≤ T)
    {ς₁ : ℝ} (hς₁ : ς₁ ≠ 0) (ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ : SpatialL2 a b)
    (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    gamePayoffConst (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT =
      WithLp.toLp 2 fun _ ↦
        (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ).basePayoff 0 +
          ((ς₃ / ς₁) * (Real.exp (ς₁ * T) - 1)) • mulCoordOp a b ξ +
          ((ς₃ / ς₁ ^ 2) * (Real.exp (ς₁ * T) - 1) - (ς₃ / ς₁) * T) • mulCoordOp a b ς₀ := by
  let G := cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ
  refine PiLp.ext fun i ↦ ?_; fin_cases i; rw [gamePayoffConst_apply]
  have hi0 : ((fun i : Fin 1 ↦ i) ⟨0, Nat.le_refl 1⟩) = 0 := rfl; simp only [hi0]
  have hbw := backwardOperator_cournotStationaryGame_ne hT hς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ
  have hdrift :
      (⟨fun t ↦ backwardOperator G hT 0 t (G.drift 0 t), by fun_prop⟩ :
        C(Icc 0 T, SpatialL2 a b)) =
      ⟨fun t ↦ ((ς₃ / ς₁) * (Real.exp (ς₁ * (T - t)) - 1)) • mulCoordOp a b ς₀, by fun_prop⟩ := by
    refine ContinuousMap.ext fun t ↦ ?_
    rw [hbw]; simp only [ContinuousMap.coe_mk, G, cournotStationaryGame_drift, smul_apply]
  have hinit : backwardOperator G hT 0 ⟨0, left_mem_Icc.mpr hT⟩ (G.initDemand 0) =
      ((ς₃ / ς₁) * (Real.exp (ς₁ * T) - 1)) • mulCoordOp a b ξ := by
    rw [hbw]
    simp only [ContinuousMap.coe_mk, G, cournotStationaryGame_initDemand, smul_apply, sub_zero]
  rw [hdrift, hinit,
    iccIntegral_smul_const hT (fun t ↦ (ς₃ / ς₁) * (Real.exp (ς₁ * (T - t)) - 1))
      (by fun_prop) _ (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT),
    integral_exp_sub_one_div_zero_to_T hς₁]

/-- Exact constant payoff vector `Q` for `cournotStationaryGame` when `ς₁ = 0` (Case II). -/
theorem gamePayoffConst_cournotStationaryGame_zero {a b T : ℝ} (hT : 0 ≤ T)
    (ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ : SpatialL2 a b)
    (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    gamePayoffConst (cournotStationaryGame hT 0 ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT =
      WithLp.toLp 2 fun _ ↦
        (cournotStationaryGame hT 0 ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ).basePayoff 0 +
          (ς₃ * T) • mulCoordOp a b ξ +
          ((ς₃ / 2) * T ^ 2) • mulCoordOp a b ς₀ := by
  let G := cournotStationaryGame hT 0 ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ
  refine PiLp.ext fun i ↦ ?_; fin_cases i; rw [gamePayoffConst_apply]
  have hi0 : ((fun i : Fin 1 ↦ i) ⟨0, Nat.le_refl 1⟩) = 0 := rfl; simp only [hi0]
  have hbw := backwardOperator_cournotStationaryGame_zero hT ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ
  have hdrift :
      (⟨fun t ↦ backwardOperator G hT 0 t (G.drift 0 t), by fun_prop⟩ :
        C(Icc 0 T, SpatialL2 a b)) =
      ⟨fun t ↦ (ς₃ * (T - t)) • mulCoordOp a b ς₀, by fun_prop⟩ := by
    refine ContinuousMap.ext fun t ↦ ?_
    rw [hbw]; simp only [ContinuousMap.coe_mk, G, cournotStationaryGame_drift, smul_apply]
  have hinit : backwardOperator G hT 0 ⟨0, left_mem_Icc.mpr hT⟩ (G.initDemand 0) =
      (ς₃ * T) • mulCoordOp a b ξ := by
    rw [hbw]
    simp only [ContinuousMap.coe_mk, G, cournotStationaryGame_initDemand, smul_apply, sub_zero]
  rw [hdrift, hinit,
    iccIntegral_smul_const hT (fun t ↦ ς₃ * (T - t))
      (by fun_prop) _ (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT),
    integral_mul_sub_zero_to_T]

/-- Symmetry relation `P^{\mathrm{MNE}} = 2 P` for any self-adjoint single-market game. -/
theorem mneGameOperator_eq_two_smul_of_isSelfAdjoint {a b s T : ℝ}
    (G : DifferentialGame a b s T 1) (hsT : s ≤ T)
    (hsa : ∀ x y : MarketL2 a b 1, ⟪nneGameOperator G hsT x, y⟫ = ⟪x, nneGameOperator G hsT y⟫) :
    mneGameOperator G hsT = (2 : ℝ) • nneGameOperator G hsT := by
  refine ContinuousLinearMap.ext fun u ↦ PiLp.ext fun i ↦ ?_; fin_cases i
  have hi0 : ((fun i : Fin 1 ↦ i) ⟨0, Nat.le_refl 1⟩) = 0 := rfl; simp only [hi0]
  rw [mneGameOperator_apply_eq_nneGameOperator_add, smul_apply, PiLp.smul_apply, two_smul]
  congr 1; refine ext_inner_right ℝ fun v : SpatialL2 a b ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  have hu_eq : (WithLp.toLp 2 fun _ : Fin 1 ↦ u 0) = u := by ext j; fin_cases j; rfl
  have h1 : ⟪u 0, nneBlockEntry G hsT 0 0 v⟫ =
      ⟪u, nneGameOperator G hsT (WithLp.toLp 2 fun _ ↦ v)⟫ := by
    conv_lhs => rw [← hu_eq]
    rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton,
      nneGameOperator_apply_eq_sum, Finset.univ_unique, Finset.sum_singleton]; rfl
  have h2 : ⟪nneGameOperator G hsT u, WithLp.toLp 2 fun _ ↦ v⟫ =
      ⟪nneGameOperator G hsT u 0, v⟫ := by
    rw [PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton]; rfl
  exact h1.trans ((hsa u (WithLp.toLp 2 fun _ ↦ v)).symm.trans h2)

private lemma isSelfAdjoint_cournotLinearOp (a b θ c : ℝ) :
    IsSelfAdjoint (θ • ((mulCoordOp a b).comp (aggProdOp a b)) + c • mulCoordOp a b) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_mulCoordOp_comp_aggProdOp a b) x y,
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_mulCoordOp a b) x y]

private lemma mneGameOperator_cournotSingleMarketOp {a b s T ς₅ θ : ℝ}
    {G : DifferentialGame a b s T 1} (hsT : s ≤ T)
    (hP : nneGameOperator G hsT =
      singleMarketOp (θ • ((mulCoordOp a b).comp (aggProdOp a b)) + (ς₅ * T) • mulCoordOp a b)) :
    mneGameOperator G hsT =
      singleMarketOp
        ((2 * θ) • ((mulCoordOp a b).comp (aggProdOp a b)) + (2 * ς₅ * T) • mulCoordOp a b) := by
  rw [mneGameOperator_eq_two_smul_of_isSelfAdjoint G hsT
    (by rw [hP]; exact isSelfAdjoint_singleMarketOp (isSelfAdjoint_cournotLinearOp a b θ (ς₅ * T))),
    hP, ← singleMarketOp_smul]
  congr 1; refine ContinuousLinearMap.ext fun g ↦ ?_
  rw [smul_apply, add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
    smul_add, smul_smul, smul_smul, mul_assoc]

/-- Exact formula `P^{\mathrm{MNE}} = 2 θ₁ W₁ F + 2 ς₅ T W₁` in Case (I) (`ς₁ ≠ 0`). -/
theorem mneGameOperator_cournotStationaryGame_ne {a b T : ℝ} (hT : 0 ≤ T)
    {ς₁ : ℝ} (hς₁ : ς₁ ≠ 0) (ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ : SpatialL2 a b)
    (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    mneGameOperator (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT =
      singleMarketOp
        ((2 * cournotTheta1 ς₁ ς₂ ς₃ ς₄ T) • ((mulCoordOp a b).comp (aggProdOp a b)) +
          (2 * ς₅ * T) • mulCoordOp a b) :=
  mneGameOperator_cournotSingleMarketOp hT
    (nneGameOperator_cournotStationaryGame_ne hT hς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ)

/-- Exact formula `P^{\mathrm{MNE}} = 2 θ₂ W₁ F + 2 ς₅ T W₁` in Case (II) (`ς₁ = 0`). -/
theorem mneGameOperator_cournotStationaryGame_zero {a b T : ℝ} (hT : 0 ≤ T)
    (ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ : SpatialL2 a b)
    (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    mneGameOperator (cournotStationaryGame hT 0 ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT =
      singleMarketOp
        ((2 * cournotTheta2 ς₂ ς₃ ς₄ T) • ((mulCoordOp a b).comp (aggProdOp a b)) +
          (2 * ς₅ * T) • mulCoordOp a b) :=
  mneGameOperator_cournotSingleMarketOp hT
    (nneGameOperator_cournotStationaryGame_zero hT ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ)

/-! ### Section 4: Example 3.2 — Coercivity, Full Potentiality, and Uniqueness -/

/-- Coercivity of `singleMarketOp (θ • (W₁ ∘L F) + (ς₅ * T) • W₁)` when `0 ≤ θ`. -/
theorem isCoerciveOperator_cournotSingleMarketOp_nonneg {a b T ς₅ θ : ℝ}
    (hT : 0 ≤ T) (hς₅ : 0 ≤ ς₅) (hθ : 0 ≤ θ) :
    IsCoerciveOperator (ς₅ * a * T)
      (singleMarketOp
        (θ • ((mulCoordOp a b).comp (aggProdOp a b)) + (ς₅ * T) • mulCoordOp a b)) := by
  rw [isCoerciveOperator_iff]; intro Z
  rw [inner_singleMarketOp, norm_singleMarket_sq]
  simp only [add_apply, smul_apply, inner_add_left,
    real_inner_smul_left, inner_mulCoordOp_comp_aggProdOp]
  have h1 : 0 ≤ θ * aggProdScalar a b (Z 0) ^ 2 := mul_nonneg hθ (sq_nonneg _)
  have h2 : (ς₅ * a * T) * ‖Z 0‖ ^ 2 ≤ (ς₅ * T) * ⟪mulCoordOp a b (Z 0), Z 0⟫ := by
    have hmul := mul_le_mul_of_nonneg_left (mul_norm_sq_le_inner_mulCoordOp a b (Z 0))
      (mul_nonneg hς₅ hT)
    linarith [show ς₅ * T * (a * ‖Z 0‖ ^ 2) = (ς₅ * a * T) * ‖Z 0‖ ^ 2 by ring]
  linarith

/-- Coercivity of `singleMarketOp (θ • (W₁ ∘L F) + (ς₅ * T) • W₁)` when `θ < 0`. -/
theorem isCoerciveOperator_cournotSingleMarketOp_neg {a b T ς₅ θ : ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T) (hς₅ : 0 ≤ ς₅) (hθ : θ < 0) :
    IsCoerciveOperator ((b ^ 3 - a ^ 3) / 3 * θ + ς₅ * a * T)
      (singleMarketOp
        (θ • ((mulCoordOp a b).comp (aggProdOp a b)) + (ς₅ * T) • mulCoordOp a b)) := by
  rw [isCoerciveOperator_iff]; intro Z
  rw [inner_singleMarketOp, norm_singleMarket_sq]
  simp only [add_apply, smul_apply, inner_add_left,
    real_inner_smul_left, inner_mulCoordOp_comp_aggProdOp]
  have h1 : ((b ^ 3 - a ^ 3) / 3 * θ) * ‖Z 0‖ ^ 2 ≤ θ * aggProdScalar a b (Z 0) ^ 2 := by
    have hmul := mul_le_mul_of_nonpos_left (aggProdScalar_sq_le hab (Z 0)) hθ.le
    linarith [show θ * (((b ^ 3 - a ^ 3) / 3) * ‖Z 0‖ ^ 2) =
      ((b ^ 3 - a ^ 3) / 3 * θ) * ‖Z 0‖ ^ 2 by ring]
  have h2 : (ς₅ * a * T) * ‖Z 0‖ ^ 2 ≤ (ς₅ * T) * ⟪mulCoordOp a b (Z 0), Z 0⟫ := by
    have hmul := mul_le_mul_of_nonneg_left (mul_norm_sq_le_inner_mulCoordOp a b (Z 0))
      (mul_nonneg hς₅ hT)
    linarith [show ς₅ * T * (a * ‖Z 0‖ ^ 2) = (ς₅ * a * T) * ‖Z 0‖ ^ 2 by ring]
  linarith

/-- Coercivity of `nneGameOperator` in Case (I) (`ς₁ ≠ 0`, `0 ≤ θ₁`) with modulus `ς₅ * a * T`. -/
theorem isCoerciveOperator_cournotStationary_ne_of_nonneg {a b T : ℝ} (hT : 0 ≤ T)
    {ς₁ : ℝ} (hς₁ : ς₁ ≠ 0) (ς₂ ς₃ ς₄ : ℝ) {ς₅ : ℝ} (hς₅ : 0 ≤ ς₅)
    (hθ : 0 ≤ cournotTheta1 ς₁ ς₂ ς₃ ς₄ T)
    (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    IsCoerciveOperator (ς₅ * a * T)
      (nneGameOperator (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT) := by
  rw [nneGameOperator_cournotStationaryGame_ne hT hς₁]
  exact isCoerciveOperator_cournotSingleMarketOp_nonneg hT hς₅ hθ

/-- Coercivity of `nneGameOperator` in Case (I) (`ς₁ ≠ 0`, `θ₁ < 0`). -/
theorem isCoerciveOperator_cournotStationary_ne_of_neg {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    {ς₁ : ℝ} (hς₁ : ς₁ ≠ 0) (ς₂ ς₃ ς₄ : ℝ) {ς₅ : ℝ} (hς₅ : 0 ≤ ς₅)
    (hθ : cournotTheta1 ς₁ ς₂ ς₃ ς₄ T < 0)
    (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    IsCoerciveOperator ((b ^ 3 - a ^ 3) / 3 * cournotTheta1 ς₁ ς₂ ς₃ ς₄ T + ς₅ * a * T)
      (nneGameOperator (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT) := by
  rw [nneGameOperator_cournotStationaryGame_ne hT hς₁]
  exact isCoerciveOperator_cournotSingleMarketOp_neg hab hT hς₅ hθ

/-- Coercivity of `nneGameOperator` in Case (II) (`ς₁ = 0`, `0 ≤ θ₂`) with modulus `ς₅ * a * T`. -/
theorem isCoerciveOperator_cournotStationary_zero_of_nonneg {a b T : ℝ} (hT : 0 ≤ T)
    (ς₂ ς₃ ς₄ : ℝ) {ς₅ : ℝ} (hς₅ : 0 ≤ ς₅) (hθ : 0 ≤ cournotTheta2 ς₂ ς₃ ς₄ T)
    (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    IsCoerciveOperator (ς₅ * a * T)
      (nneGameOperator (cournotStationaryGame hT 0 ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT) := by
  rw [nneGameOperator_cournotStationaryGame_zero hT]
  exact isCoerciveOperator_cournotSingleMarketOp_nonneg hT hς₅ hθ

/-- Coercivity of `nneGameOperator` in Case (II) (`ς₁ = 0`, `θ₂ < 0`). -/
theorem isCoerciveOperator_cournotStationary_zero_of_neg {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    (ς₂ ς₃ ς₄ : ℝ) {ς₅ : ℝ} (hς₅ : 0 ≤ ς₅) (hθ : cournotTheta2 ς₂ ς₃ ς₄ T < 0)
    (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    IsCoerciveOperator ((b ^ 3 - a ^ 3) / 3 * cournotTheta2 ς₂ ς₃ ς₄ T + ς₅ * a * T)
      (nneGameOperator (cournotStationaryGame hT 0 ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT) := by
  rw [nneGameOperator_cournotStationaryGame_zero hT]
  exact isCoerciveOperator_cournotSingleMarketOp_neg hab hT hς₅ hθ

/-- Full potentiality of `cournotStationaryGame` in Case (I) (`ς₁ ≠ 0`). -/
theorem isFullPotentialGame_cournotStationary_ne {a b T : ℝ} (hT : 0 ≤ T)
    {ς₁ : ℝ} (hς₁ : ς₁ ≠ 0) (ς₂ ς₃ ς₄ ς₅ : ℝ)
    (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    IsFullPotentialGame a b
      (payoffVector (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT) := by
  refine isFullPotentialGame_payoffVector_of_isSelfAdjoint _ hT ?_
  rw [nneGameOperator_cournotStationaryGame_ne hT hς₁]
  exact isSelfAdjoint_singleMarketOp (isSelfAdjoint_cournotLinearOp a b _ (ς₅ * T))

/-- Full potentiality of `cournotStationaryGame` in Case (II) (`ς₁ = 0`). -/
theorem isFullPotentialGame_cournotStationary_zero {a b T : ℝ} (hT : 0 ≤ T)
    (ς₂ ς₃ ς₄ ς₅ : ℝ) (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b))
    (ξ : SpatialL2 a b) :
    IsFullPotentialGame a b
      (payoffVector (cournotStationaryGame hT 0 ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT) := by
  refine isFullPotentialGame_payoffVector_of_isSelfAdjoint _ hT ?_
  rw [nneGameOperator_cournotStationaryGame_zero hT]
  exact isSelfAdjoint_singleMarketOp (isSelfAdjoint_cournotLinearOp a b _ (ς₅ * T))

/-- Existence and uniqueness of `IsNNEVI` in Case (I) (`ς₁ ≠ 0`) under Example 3.2 positivity. -/
theorem existsUnique_isNNEVI_cournotStationary_ne {a b T : ℝ} (ha : 0 < a) (hab : a < b)
    (hT : 0 < T) {ς₁ : ℝ} (hς₁ : ς₁ ≠ 0) (ς₂ ς₃ ς₄ : ℝ) {ς₅ : ℝ} (hς₅ : 0 < ς₅)
    (hpos : 0 < (b ^ 3 - a ^ 3) / 3 * cournotTheta1 ς₁ ς₂ ς₃ ς₄ T + ς₅ * a * T)
    (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    ∃! u : MarketL2 a b 1,
      IsNNEVI (cournotStationaryGame hT.le ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT.le u := by
  by_cases hθ : 0 ≤ cournotTheta1 ς₁ ς₂ ς₃ ς₄ T
  · exact existsUnique_isNNEVI hab _ hT.le (by positivity)
      (isCoerciveOperator_cournotStationary_ne_of_nonneg hT.le hς₁ ς₂ ς₃ ς₄ hς₅.le hθ ς₀ ς₆ ς₇ ξ)
  · exact existsUnique_isNNEVI hab _ hT.le hpos
      (isCoerciveOperator_cournotStationary_ne_of_neg hab.le hT.le hς₁ ς₂ ς₃ ς₄ hς₅.le
        (lt_of_not_ge hθ) ς₀ ς₆ ς₇ ξ)

/-- Existence and uniqueness of `IsNNEVI` in Case (II) (`ς₁ = 0`) under Example 3.2 positivity. -/
theorem existsUnique_isNNEVI_cournotStationary_zero {a b T : ℝ} (ha : 0 < a) (hab : a < b)
    (hT : 0 < T) (ς₂ ς₃ ς₄ : ℝ) {ς₅ : ℝ} (hς₅ : 0 < ς₅)
    (hpos : 0 < (b ^ 3 - a ^ 3) / 3 * cournotTheta2 ς₂ ς₃ ς₄ T + ς₅ * a * T)
    (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    ∃! u : MarketL2 a b 1,
      IsNNEVI (cournotStationaryGame hT.le 0 ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT.le u := by
  by_cases hθ : 0 ≤ cournotTheta2 ς₂ ς₃ ς₄ T
  · exact existsUnique_isNNEVI hab _ hT.le (by positivity)
      (isCoerciveOperator_cournotStationary_zero_of_nonneg hT.le ς₂ ς₃ ς₄ hς₅.le hθ ς₀ ς₆ ς₇ ξ)
  · exact existsUnique_isNNEVI hab _ hT.le hpos
      (isCoerciveOperator_cournotStationary_zero_of_neg hab.le hT.le ς₂ ς₃ ς₄ hς₅.le
        (lt_of_not_ge hθ) ς₀ ς₆ ς₇ ξ)

/-! ### Section 5: Example 4.1 (Negative Definiteness) and Remark 4.1 (`ς₅ = 0`) -/

private lemma neg_singleMarketOp_cournot (a b T ς₅ θ : ℝ) :
    -singleMarketOp
      ((2 * θ) • ((mulCoordOp a b).comp (aggProdOp a b)) + (2 * ς₅ * T) • mulCoordOp a b) =
    singleMarketOp
      ((-2 * θ) • ((mulCoordOp a b).comp (aggProdOp a b)) +
        ((-2 * ς₅) * T) • mulCoordOp a b) := by
  refine ContinuousLinearMap.ext fun u ↦ PiLp.ext fun i ↦ ?_
  simp only [neg_apply, PiLp.neg_apply, singleMarketOp_apply,
    add_apply, smul_apply, neg_add, ← neg_smul, neg_mul]

private lemma isNegativeDefiniteOperator_mneSingleMarketOp_nonpos {a b T ς₅ θ : ℝ}
    (hT : 0 ≤ T) (hς₅ : ς₅ ≤ 0) (hθ : θ ≤ 0) :
    IsNegativeDefiniteOperator (-2 * (ς₅ * a * T))
      (singleMarketOp
        ((2 * θ) • ((mulCoordOp a b).comp (aggProdOp a b)) + (2 * ς₅ * T) • mulCoordOp a b)) := by
  rw [isNegativeDefiniteOperator_iff_isCoerciveOperator_neg, neg_singleMarketOp_cournot,
    show -2 * (ς₅ * a * T) = (-2 * ς₅) * a * T by ring]
  exact isCoerciveOperator_cournotSingleMarketOp_nonneg hT (by linarith) (by linarith)

private lemma isNegativeDefiniteOperator_mneSingleMarketOp_pos {a b T ς₅ θ : ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T) (hς₅ : ς₅ ≤ 0) (hθ : 0 < θ) :
    IsNegativeDefiniteOperator (-2 * ((b ^ 3 - a ^ 3) / 3 * θ + ς₅ * a * T))
      (singleMarketOp
        ((2 * θ) • ((mulCoordOp a b).comp (aggProdOp a b)) + (2 * ς₅ * T) • mulCoordOp a b)) := by
  rw [isNegativeDefiniteOperator_iff_isCoerciveOperator_neg, neg_singleMarketOp_cournot,
    show -2 * ((b ^ 3 - a ^ 3) / 3 * θ + ς₅ * a * T) =
      (b ^ 3 - a ^ 3) / 3 * (-2 * θ) + (-2 * ς₅) * a * T by ring]
  exact isCoerciveOperator_cournotSingleMarketOp_neg hab hT (by linarith) (by linarith)

/-- Negative definiteness of `mneGameOperator` in Case (I) (`ς₁ ≠ 0`, `θ₁ ≤ 0`). -/
theorem isNegativeDefiniteOperator_mne_cournotStationary_ne_of_nonpos {a b T : ℝ} (hT : 0 ≤ T)
    {ς₁ : ℝ} (hς₁ : ς₁ ≠ 0) (ς₂ ς₃ ς₄ : ℝ) {ς₅ : ℝ} (hς₅ : ς₅ ≤ 0)
    (hθ : cournotTheta1 ς₁ ς₂ ς₃ ς₄ T ≤ 0)
    (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    IsNegativeDefiniteOperator (-2 * (ς₅ * a * T))
      (mneGameOperator (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT) := by
  rw [mneGameOperator_cournotStationaryGame_ne hT hς₁]
  exact isNegativeDefiniteOperator_mneSingleMarketOp_nonpos hT hς₅ hθ

/-- Negative definiteness of `mneGameOperator` in Case (I) (`ς₁ ≠ 0`, `0 < θ₁`). -/
theorem isNegativeDefiniteOperator_mne_cournotStationary_ne_of_pos {a b T : ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T) {ς₁ : ℝ} (hς₁ : ς₁ ≠ 0) (ς₂ ς₃ ς₄ : ℝ)
    {ς₅ : ℝ} (hς₅ : ς₅ ≤ 0) (hθ : 0 < cournotTheta1 ς₁ ς₂ ς₃ ς₄ T)
    (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    IsNegativeDefiniteOperator
      (-2 * ((b ^ 3 - a ^ 3) / 3 * cournotTheta1 ς₁ ς₂ ς₃ ς₄ T + ς₅ * a * T))
      (mneGameOperator (cournotStationaryGame hT ς₁ ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT) := by
  rw [mneGameOperator_cournotStationaryGame_ne hT hς₁]
  exact isNegativeDefiniteOperator_mneSingleMarketOp_pos hab hT hς₅ hθ

/-- Negative definiteness of `mneGameOperator` in Case (II) (`ς₁ = 0`, `θ₂ ≤ 0`). -/
theorem isNegativeDefiniteOperator_mne_cournotStationary_zero_of_nonpos {a b T : ℝ} (hT : 0 ≤ T)
    (ς₂ ς₃ ς₄ : ℝ) {ς₅ : ℝ} (hς₅ : ς₅ ≤ 0) (hθ : cournotTheta2 ς₂ ς₃ ς₄ T ≤ 0)
    (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    IsNegativeDefiniteOperator (-2 * (ς₅ * a * T))
      (mneGameOperator (cournotStationaryGame hT 0 ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT) := by
  rw [mneGameOperator_cournotStationaryGame_zero hT]
  exact isNegativeDefiniteOperator_mneSingleMarketOp_nonpos hT hς₅ hθ

/-- Negative definiteness of `mneGameOperator` in Case (II) (`ς₁ = 0`, `0 < θ₂`). -/
theorem isNegativeDefiniteOperator_mne_cournotStationary_zero_of_pos {a b T : ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T) (ς₂ ς₃ ς₄ : ℝ)
    {ς₅ : ℝ} (hς₅ : ς₅ ≤ 0) (hθ : 0 < cournotTheta2 ς₂ ς₃ ς₄ T)
    (ς₀ ς₆ : SpatialL2 a b) (ς₇ : C(Icc 0 T, SpatialL2 a b)) (ξ : SpatialL2 a b) :
    IsNegativeDefiniteOperator
      (-2 * ((b ^ 3 - a ^ 3) / 3 * cournotTheta2 ς₂ ς₃ ς₄ T + ς₅ * a * T))
      (mneGameOperator (cournotStationaryGame hT 0 ς₂ ς₃ ς₄ ς₅ ς₀ ς₆ ς₇ ξ) hT) := by
  rw [mneGameOperator_cournotStationaryGame_zero hT]
  exact isNegativeDefiniteOperator_mneSingleMarketOp_pos hab hT hς₅ hθ

private noncomputable def zeroMomentSpatialL2 (a b : ℝ) : SpatialL2 a b :=
  let φ : ℝ → ℝ := fun x ↦ ((b ^ 2 - a ^ 2) / 2) * x - (b ^ 3 - a ^ 3) / 3
  continuousToSpatialL2 a b φ (by fun_prop : Continuous φ).continuousOn

private lemma aggProdScalar_zeroMomentSpatialL2 {a b : ℝ} (hab : a ≤ b) :
    aggProdScalar a b (zeroMomentSpatialL2 a b) = 0 := by
  rw [aggProdScalar_eq_integral]
  let φ : ℝ → ℝ := fun x ↦ ((b ^ 2 - a ^ 2) / 2) * x - (b ^ 3 - a ^ 3) / 3
  have hae : (fun x ↦ x * (zeroMomentSpatialL2 a b : ℝ → ℝ) x) =ᵐ[spatialMeasure a b]
      fun x ↦ ((b ^ 2 - a ^ 2) / 2) * x ^ 2 - ((b ^ 3 - a ^ 3) / 3) * x := by
    filter_upwards
      [continuousToSpatialL2_coeFn a b φ (by fun_prop : Continuous φ).continuousOn] with x hx
    change x * (continuousToSpatialL2 a b φ
      (by fun_prop : Continuous φ).continuousOn : ℝ → ℝ) x = _
    rw [hx]; dsimp only [φ]; ring
  rw [integral_congr_ae hae]
  change ∫ x in Icc a b, (((b ^ 2 - a ^ 2) / 2) * x ^ 2 - ((b ^ 3 - a ^ 3) / 3) * x) = 0
  have hid : ∫ x in a..b, x = (b ^ 2 - a ^ 2) / 2 := integral_id
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ ↦ ((b ^ 2 - a ^ 2) / 2) * x ^ 2).intervalIntegrable
        a b)
      ((by fun_prop : Continuous fun x : ℝ ↦ ((b ^ 3 - a ^ 3) / 3) * x).intervalIntegrable a b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow, hid]
  norm_num; ring

private lemma zeroMomentSpatialL2_ne_zero {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    zeroMomentSpatialL2 a b ≠ 0 := by
  intro hzero
  let φ : ℝ → ℝ := fun x ↦ ((b ^ 2 - a ^ 2) / 2) * x - (b ^ 3 - a ^ 3) / 3
  have hae : φ =ᵐ[spatialMeasure a b] 0 :=
    (continuousToSpatialL2_coeFn a b φ (by fun_prop : Continuous φ).continuousOn).symm.trans
      (hzero ▸ Lp.coeFn_zero ℝ 2 (spatialMeasure a b))
  have hφb : 0 < φ b := by
    have hfac : ((b ^ 2 - a ^ 2) / 2) * b - (b ^ 3 - a ^ 3) / 3 =
        (b - a) ^ 2 * (b + 2 * a) / 6 := by ring
    change 0 < ((b ^ 2 - a ^ 2) / 2) * b - (b ^ 3 - a ^ 3) / 3
    rw [hfac]; have hba : 0 < b - a := sub_pos.mpr hab; have h2ba : 0 < b + 2 * a := by linarith
    positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((by fun_prop : Continuous φ).continuousAt.eventually (lt_mem_nhds hφb))
  let r := max a (b - δ / 2)
  have hrb : r < b := max_lt hab (by linarith)
  have hsub : Ioo r b ⊆ Icc a b := fun x hx ↦ ⟨le_trans (le_max_left _ _) hx.1.le, hx.2.le⟩
  have hnull : spatialMeasure a b (Ioo r b) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae)
    have hxφ : 0 < φ x := hδ (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [lt_of_le_of_lt (le_max_right a (b - δ / 2)) hx.1], by linarith [hx.2]⟩)
    simp [hxφ.ne']
  have hpos_meas : 0 < spatialMeasure a b (Ioo r b) := by
    change 0 < (volume.restrict (Icc a b)) (Ioo r b)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hrb)
  exact hpos_meas.ne' hnull

/-- Remark 4.1: when `ς₅ = 0` and `0 ≤ θ`, `P = singleMarketOp (θ • (W₁ ∘L F))`
is positive semidefinite (`0 ≤ ⟪P Z, Z⟫`), yet not `IsCoerciveOperator ε P` for any `ε > 0`. -/
theorem nneSingleMarketOp_semidefinite_not_coercive_of_varsigma5_zero {a b θ : ℝ}
    (ha : 0 < a) (hab : a < b) (hθ : 0 ≤ θ) :
    let P := singleMarketOp (θ • ((mulCoordOp a b).comp (aggProdOp a b)))
    (∀ Z : MarketL2 a b 1, 0 ≤ ⟪P Z, Z⟫) ∧ ∀ {ε : ℝ}, 0 < ε → ¬ IsCoerciveOperator ε P := by
  intro P; refine ⟨fun Z ↦ ?_, fun {ε} hε hcoer ↦ ?_⟩
  · rw [inner_singleMarketOp]; simp only [smul_apply, real_inner_smul_left,
      inner_mulCoordOp_comp_aggProdOp]; exact mul_nonneg hθ (sq_nonneg _)
  · let Z : MarketL2 a b 1 := WithLp.toLp 2 fun _ ↦ zeroMomentSpatialL2 a b
    have hZ_norm : 0 < ‖Z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr
      (fun h ↦ zeroMomentSpatialL2_ne_zero ha hab (congrArg (fun w ↦ w 0) h)))
    have hP0 : ⟪P Z, Z⟫ = 0 := by
      rw [inner_singleMarketOp]; dsimp only [P]
      rw [smul_apply, real_inner_smul_left, inner_mulCoordOp_comp_aggProdOp,
        aggProdScalar_zeroMomentSpatialL2 hab.le]; ring
    have hle := hcoer Z; rw [hP0] at hle; nlinarith

/-- Remark 4.1: when `ς₅ = 0` and `θ ≤ 0`,
`P^{\mathrm{MNE}} = singleMarketOp ((2 * θ) • (W₁ ∘L F))` is negative semidefinite, yet not
`IsNegativeDefiniteOperator ε' P^{\mathrm{MNE}}` for any `ε' > 0`. -/
theorem mneSingleMarketOp_semidefinite_not_negDef_of_varsigma5_zero {a b θ : ℝ}
    (ha : 0 < a) (hab : a < b) (hθ : θ ≤ 0) :
    let PM := singleMarketOp ((2 * θ) • ((mulCoordOp a b).comp (aggProdOp a b)))
    (∀ Z : MarketL2 a b 1, ⟪PM Z, Z⟫ ≤ 0) ∧
      ∀ {ε' : ℝ}, 0 < ε' → ¬ IsNegativeDefiniteOperator ε' PM := by
  intro PM; refine ⟨fun Z ↦ ?_, fun {ε'} hε' hnd ↦ ?_⟩
  · rw [inner_singleMarketOp]
    simp only [smul_apply, real_inner_smul_left, inner_mulCoordOp_comp_aggProdOp]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  · let Z : MarketL2 a b 1 := WithLp.toLp 2 fun _ ↦ zeroMomentSpatialL2 a b
    have hZ_norm : 0 < ‖Z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr
      (fun h ↦ zeroMomentSpatialL2_ne_zero ha hab (congrArg (fun w ↦ w 0) h)))
    have hP0 : ⟪PM Z, Z⟫ = 0 := by
      rw [inner_singleMarketOp]; dsimp only [PM]
      rw [smul_apply, real_inner_smul_left, inner_mulCoordOp_comp_aggProdOp,
        aggProdScalar_zeroMomentSpatialL2 hab.le]; ring
    have hle := hnd Z; rw [hP0] at hle; nlinarith

/-! ### Section 6: Erratum 4 and Intended-Domain Numerical Parameter Witnesses -/

/-- Printed interaction coefficient `θ_{1,\mathrm{paper}}` in Examples 3.2 and 4.1 (lines 796, 912)
with unsubtracted `e^{ς₁ T}`. -/
@[expose] noncomputable def cournotTheta1Paper (ς₁ ς₂ ς₃ ς₄ T : ℝ) : ℝ :=
  (ς₂ * ς₃ / ς₁ + ς₄) * T - (ς₂ * ς₃ / ς₁ ^ 2) * Real.exp (ς₁ * T)

/-- Definitional unfolding of `cournotTheta1Paper`. -/
theorem cournotTheta1Paper_def (ς₁ ς₂ ς₃ ς₄ T : ℝ) :
    cournotTheta1Paper ς₁ ς₂ ς₃ ς₄ T =
      (ς₂ * ς₃ / ς₁ + ς₄) * T - (ς₂ * ς₃ / ς₁ ^ 2) * Real.exp (ς₁ * T) := rfl

/-- Erratum 4 witness: for `[a, b] = [1, 2]`, `T = 1`, `ς₁ = 1`, `ς₂ = 2`, `ς₃ = 1`, `ς₄ = 2`,
`ς₅ = -1/2`, the printed threshold `(b^3 - a^3)/3 * θ_{1,\mathrm{paper}} + ς₅ * a * T < 0` holds,
whereas the true mixed operator `mneGameOperator` is not negative definite for any `ε' > 0`. -/
theorem not_isNegativeDefinite_cournot_paperTheta1
    (ς₀ ς₆ : SpatialL2 1 2) (ς₇ : C(Icc (0 : ℝ) 1, SpatialL2 1 2)) (ξ : SpatialL2 1 2) :
    ((2 : ℝ) ^ 3 - 1 ^ 3) / 3 * cournotTheta1Paper 1 2 1 2 1 + (-1 / 2 : ℝ) * 1 * 1 < 0 ∧
      ∀ {ε' : ℝ}, 0 < ε' →
        ¬ IsNegativeDefiniteOperator ε'
          (mneGameOperator
            (cournotStationaryGame zero_le_one 1 2 1 2 (-1 / 2) ς₀ ς₆ ς₇ ξ) zero_le_one) := by
  have hexp_gt : 2.7 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp_lt : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  refine ⟨?_, fun {ε'} hε' hnd ↦ ?_⟩
  · simp only [cournotTheta1Paper, mul_one, one_pow, div_one]; linarith
  · let u1 : MarketL2 1 2 1 := WithLp.toLp 2 fun _ ↦ constL2 1 2 1
    have hagg : aggProdScalar 1 2 (constL2 1 2 1) = 3 / 2 := by
      rw [aggProdScalar_apply, inner_idSpatialL2_constL2 (by norm_num)]; norm_num
    have hmul1 : ⟪mulCoordOp 1 2 (constL2 1 2 1), constL2 1 2 1⟫ = 3 / 2 := by
      rw [mulCoordOp_constL2_one, inner_idSpatialL2_constL2 (by norm_num)]; norm_num
    have hnorm1 : ‖u1‖ ^ 2 = 1 := by
      rw [norm_singleMarket_sq]; change ‖constL2 1 2 1‖ ^ 2 = 1
      rw [norm_constL2_sq (by norm_num) 1]; norm_num
    have hquad :
        ⟪mneGameOperator
          (cournotStationaryGame zero_le_one 1 2 1 2 (-1 / 2) ς₀ ς₆ ς₇ ξ) zero_le_one u1, u1⟫ =
          51 / 2 - 9 * Real.exp 1 := by
      rw [mneGameOperator_cournotStationaryGame_ne zero_le_one one_ne_zero, inner_singleMarketOp]
      simp only [u1, add_apply, smul_apply, inner_add_left, real_inner_smul_left,
        inner_mulCoordOp_comp_aggProdOp, hagg, hmul1, cournotTheta1, mul_one, one_pow, div_one]
      ring
    have hle := hnd u1; rw [hquad, hnorm1] at hle; nlinarith

/-- Example 3.2 intended-domain parameter witness (`[a, b] = [1, 2]`, `T = 1`, `ς₁ = 0`,
`ς₂ = 1/2`, `ς₃ = 2`, `ς₄ = 0`, `ς₅ = 2`): threshold equals `5 / 6 > 0`, yielding coercivity
and a unique variational equilibrium. -/
theorem cournot_example32_parameter_witness
    (ς₀ ς₆ : SpatialL2 1 2) (ς₇ : C(Icc (0 : ℝ) 1, SpatialL2 1 2)) (ξ : SpatialL2 1 2) :
    ((2 : ℝ) ^ 3 - 1 ^ 3) / 3 * cournotTheta2 (1 / 2) 2 0 1 + 2 * 1 * 1 = 5 / 6 ∧
      IsCoerciveOperator (5 / 6)
        (nneGameOperator
          (cournotStationaryGame zero_le_one 0 (1 / 2) 2 0 2 ς₀ ς₆ ς₇ ξ) zero_le_one) ∧
      ∃! u : MarketL2 1 2 1,
        IsNNEVI (cournotStationaryGame zero_le_one 0 (1 / 2) 2 0 2 ς₀ ς₆ ς₇ ξ) zero_le_one u := by
  have hθ : cournotTheta2 (1 / 2) 2 0 1 = -1 / 2 := by rw [cournotTheta2_def]; norm_num
  have hθ_lt : cournotTheta2 (1 / 2) 2 0 1 < 0 := by linarith [hθ]
  have hcoer : IsCoerciveOperator (5 / 6)
      (nneGameOperator
        (cournotStationaryGame zero_le_one 0 (1 / 2) 2 0 2 ς₀ ς₆ ς₇ ξ) zero_le_one) := by
    have h := isCoerciveOperator_cournotStationary_zero_of_neg (by norm_num) zero_le_one
      (1 / 2) 2 0 (ς₅ := 2) (by norm_num) hθ_lt ς₀ ς₆ ς₇ ξ
    rwa [hθ, show ((2 : ℝ) ^ 3 - 1 ^ 3) / 3 * (-1 / 2) + 2 * 1 * 1 = 5 / 6 by norm_num] at h
  exact ⟨by rw [hθ]; norm_num, hcoer,
    existsUnique_isNNEVI (by norm_num : (1 : ℝ) < 2) _ zero_le_one (by norm_num) hcoer⟩

/-- Example 4.1 intended-domain parameter witness (`[a, b] = [1, 2]`, `T = 1`, `ς₁ = 0`,
`ς₂ = 1/2`, `ς₃ = 2`, `ς₄ = -1/2`, `ς₅ = -1/2`): threshold equals `-17 / 6 < 0`, yielding
negative definiteness of `mneGameOperator`. -/
theorem cournot_example41_parameter_witness
    (ς₀ ς₆ : SpatialL2 1 2) (ς₇ : C(Icc (0 : ℝ) 1, SpatialL2 1 2)) (ξ : SpatialL2 1 2) :
    ((2 : ℝ) ^ 3 - 1 ^ 3) / 3 * cournotTheta2 (1 / 2) 2 (-1 / 2) 1 + (-1 / 2) * 1 * 1 = -17 / 6 ∧
      IsNegativeDefiniteOperator 1
        (mneGameOperator
          (cournotStationaryGame zero_le_one 0 (1 / 2) 2 (-1 / 2) (-1 / 2) ς₀ ς₆ ς₇ ξ)
          zero_le_one) := by
  have hθ : cournotTheta2 (1 / 2) 2 (-1 / 2) 1 = -1 := by rw [cournotTheta2_def]; norm_num
  have hθ_le : cournotTheta2 (1 / 2) 2 (-1 / 2) 1 ≤ 0 := by linarith [hθ]
  refine ⟨by rw [hθ]; norm_num, ?_⟩
  have hnd := isNegativeDefiniteOperator_mne_cournotStationary_zero_of_nonpos zero_le_one
    (1 / 2) 2 (-1 / 2) (ς₅ := -1 / 2) (by norm_num) hθ_le ς₀ ς₆ ς₇ ξ
  intro Z; have h := hnd Z; linarith

/-- Erratum 7 witness: `W_1 = mulCoordOp 1 2` and `F = aggProdOp 1 2` do not commute on
`SpatialL2 1 2`, so `(F ∘ W_1)^* ≠ (W_1 ∘ F)^*` (line 853 prints `(B_{ii}(t) Y_i(t))^*` in
`\mathfrak{P}_i(t)` instead of `(Y_i(t) B_{ii}(t))^* = B_{ii}^*(t) Y_i^*(t)`). -/
theorem not_adjoint_comp_eq_comm_cournot :
    ((aggProdOp 1 2).comp (mulCoordOp 1 2)).adjoint ≠
      ((mulCoordOp 1 2).comp (aggProdOp 1 2)).adjoint := by
  intro h
  have hinner :
      ⟪((aggProdOp 1 2).comp (mulCoordOp 1 2)).adjoint (constL2 1 2 1), constL2 1 2 1⟫ =
        ⟪((mulCoordOp 1 2).comp (aggProdOp 1 2)).adjoint (constL2 1 2 1), constL2 1 2 1⟫ := by
    rw [h]
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left] at hinner
  simp only [ContinuousLinearMap.comp_apply, mulCoordOp_constL2_one, aggProdOp_apply,
    aggProdScalar_apply] at hinner
  have h1 : ⟪constL2 1 2 1, constL2 1 2 ⟪idSpatialL2 1 2, idSpatialL2 1 2⟫⟫ = 7 / 3 := by
    have hsmul : constL2 1 2 ⟪idSpatialL2 1 2, idSpatialL2 1 2⟫ =
        ⟪idSpatialL2 1 2, idSpatialL2 1 2⟫ • constL2 1 2 1 := by
      conv_lhs => rw [← mul_one ⟪idSpatialL2 1 2, idSpatialL2 1 2⟫]
      rw [constL2_smul]
    rw [hsmul, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      norm_constL2_sq (by norm_num) 1, norm_idSpatialL2_sq (by norm_num)]
    norm_num
  have h2 : ⟪constL2 1 2 1, mulCoordOp 1 2 (constL2 1 2 ⟪idSpatialL2 1 2, constL2 1 2 1⟫)⟫ =
      9 / 4 := by
    have hsmul : constL2 1 2 ⟪idSpatialL2 1 2, constL2 1 2 1⟫ =
        ⟪idSpatialL2 1 2, constL2 1 2 1⟫ • constL2 1 2 1 := by
      conv_lhs => rw [← mul_one ⟪idSpatialL2 1 2, constL2 1 2 1⟫]
      rw [constL2_smul]
    have hcomm : ⟪constL2 1 2 1, idSpatialL2 1 2⟫ = ⟪idSpatialL2 1 2, constL2 1 2 1⟫ :=
      real_inner_comm _ _
    rw [hsmul, map_smul, mulCoordOp_constL2_one, real_inner_smul_right,
      hcomm, inner_idSpatialL2_constL2 (by norm_num)]
    norm_num
  linarith

end Papers.arxiv_2508_07623
