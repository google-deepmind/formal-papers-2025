module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Burman, Peter Hansbo, Mats G. Larson,
   "Hybridized Augmented Lagrangian Methods for Contact Problems", arXiv:2501.16882 (v1),
   https://arxiv.org/abs/2501.16882. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16882.HybridNitsche

import PaperLib.Topology.FixedPoint.AcuteAngleZero
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Hybridized Nitsche Well-Posedness and Best Approximation Estimates

This module proves the discrete existence and uniqueness theorems (Proposition 3.1 in Case 1 and
Case 2) via Brouwer's acute-angle zero theorem and the best-approximation error estimates
(Theorem 3.1) for the hybridized augmented Lagrangian Nitsche method under standard Lean axioms.

## Main declarations

* Proposition 3.1 (well-posedness & stability): `existsUnique_discrete_solution_case2`,
  `existsUnique_discrete_solution_case1`, `existsUnique_discrete_solution_and_stability`.
* Theorem 3.1 (best approximation): `best_approximation_estimate`,
  `best_approximation_estimate_uniform`.

## Source correspondence

Corresponds to `contact-hybrid-arXiv.tex` (`arXiv:2501.16882v1`):
* Section 3.2 (Proposition 3.1, Theorem 3.1, lines 441--588):
  `existsUnique_discrete_solution_case2`, `existsUnique_discrete_solution_case1`,
  `existsUnique_discrete_solution_and_stability`, `best_approximation_estimate`,
  `best_approximation_estimate_uniform`.

## Formalization notes

In `arXiv:2501.16882v1` Section 3.2:
* Proposition 3.1 (lines 441--451) and Theorem 3.1 (lines 505--520) state well-posedness and best
  approximation without recording the quantitative lower bounds on `\gamma_0` (`C_1 < \gamma_0` and
  `6 C_1 < \gamma_0`), mentioning only "\gamma_0 large enough" inside the proofs (lines 466, 563).
* In Case 1 (`a_0 = 0`, `l_0 = 0`), uniqueness also requires an equality coupling on some boundary
  (`mode i₀ = .equality`) on which the discrete hybrid space acts injectively via `jumpHybrid i₀`.
* On line 548, the proof of Theorem 3.1 estimates `\| DS_i(\theta) \|` by a Young split using
  `\sigma_n` and `[\theta_n]_i` with factor `2` on the square of a difference (lines 576--586 omit
  the Cauchy-Schwarz factor `2` in `(a-b)^2 \le 2a^2 + 2b^2` and mis-symbol `[\bfu - \bfv_h]_i` on
  line 517). All formalized theorems incorporate the explicit thresholds and exact constants.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2501_16882

open Filter MeasureTheory Metric Module Set Submodule WithLp
open scoped ENNReal InnerProductSpace NNReal Topology

section Section3WellPosednessAndConvergence

variable {V₀ : Type*} {V : Fin 2 → Type*}
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  {α : Fin 2 → Type*} [∀ i, MeasurableSpace (α i)] (μC : ∀ i, Measure (α i))

private theorem continuous_formA_on_discrete (hc : HybridCase)
    (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ) (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    [FiniteDimensional ℝ Vh₀] [∀ i, FiniteDimensional ℝ (Vh i)]
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (v : discreteProductSubmodule Vh₀ Vh) :
    Continuous (fun w : discreteProductSubmodule Vh₀ Vh ↦
      formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode w.1 v.1) := by
  let Wh := discreteProductSubmodule Vh₀ Vh
  have hcont_σn (i : Fin 2) : Continuous (fun w : Wh ↦ σn i (w.1.snd i)) := by
    let φ : Wh →ₗ[ℝ] Lp ℝ 2 (μC i) :=
      { toFun := fun w ↦ σn i (w.1.snd i)
        map_add' := fun w₁ w₂ ↦ by simp [map_add]
        map_smul' := fun c w ↦ by simp [map_smul] }
    exact φ.continuous_of_finiteDimensional
  have hcont_S (i : Fin 2) :
      Continuous (fun w : Wh ↦
        nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i w.1) := by
    refine (continuous_lpConstraintOp (mode i)).comp ?_
    have h1 : Continuous (fun w : Wh ↦ σn i (w.1.snd i)) := hcont_σn i
    have h2 : Continuous (fun w : Wh ↦
        nitschePenalty γ₀ (h i) • (jumpDisp μC jumpHybrid jumpBody i w.1 - ρ i)) :=
      (continuous_const (y := nitschePenalty γ₀ (h i))).smul
        (((jumpDispCLM μC jumpHybrid jumpBody i).continuous.comp continuous_subtype_val).sub
          continuous_const)
    exact h1.sub h2
  have hcont_DS (i : Fin 2) :
      Continuous (fun w : Wh ↦
        formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i w.1 v.1) := by
    simp only [formBi_def]
    exact continuous_const.mul (Continuous.inner (hcont_S i) continuous_const)
  have ha : Continuous (fun w : Wh ↦ activeFormA hc a₀ aBody w.1 v.1) := by
    let φa : Wh →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ activeFormA hc a₀ aBody w.1 v.1
        map_add' := fun w₁ w₂ ↦ activeFormA_add_left hc a₀ aBody w₁.1 w₂.1 v.1
        map_smul' := fun c w ↦ activeFormA_smul_left hc a₀ aBody c w.1 v.1 }
    exact φa.continuous_of_finiteDimensional
  have hb : Continuous (fun w : Wh ↦
      formB μC σn jumpHybrid jumpBody ρ γ₀ h mode w.1 v.1) := by
    simp only [formB_def, Fin.sum_univ_two]
    exact (hcont_DS 0).add (hcont_DS 1)
  have hc_cont : Continuous (fun w : Wh ↦ formC μC σn γ₀ h w.1 v.1) := by
    let φc : Wh →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ formC μC σn γ₀ h w.1 v.1
        map_add' := fun w₁ w₂ ↦ formC_add_left μC σn γ₀ h w₁.1 w₂.1 v.1
        map_smul' := fun c w ↦ by
          simpa using formC_smul_left μC σn γ₀ h c w.1 v.1 }
    exact φc.continuous_of_finiteDimensional
  exact (ha.add hb).sub hc_cont

private theorem exists_discrete_solution_of_coercive (hc : HybridCase)
    (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ) (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    [FiniteDimensional ℝ Vh₀] [∀ i, FiniteDimensional ℝ (Vh i)]
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode)
    (hcoer_sphere : ∃ c₀ > 0, ∃ b₀ : ℝ,
      ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
        c₀ * ‖w‖ ^ 2 - b₀ * ‖w‖ ≤
          formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode w w - formL l₀ lBody w) :
    ∃ u_h : discreteProductSubmodule Vh₀ Vh,
      ∀ v : discreteProductSubmodule Vh₀ Vh,
        formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h.1 v.1 =
          formL l₀ lBody v.1 := by
  let Wh := discreteProductSubmodule Vh₀ Vh
  let d := Module.finrank ℝ Wh
  let b := Module.finBasis ℝ Wh
  let e₀ : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] Wh :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).trans b.equivFun.symm
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] Wh := e₀.toContinuousLinearEquiv
  let resLin (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
    { toFun := fun η ↦
        formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode (e ξ).1 (e η).1 -
          formL l₀ lBody (e η).1
      map_add' := fun η₁ η₂ ↦ by
        simp only [map_add, Submodule.coe_add,
          formA_add_right μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode, formL_add]
        ring
      map_smul' := fun c η ↦ by
        simp only [map_smul, SetLike.val_smul,
          formA_smul_right μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode, formL_smul,
          smul_eq_mul, RingHom.id_apply]
        ring }
  let resCLM (ξ : EuclideanSpace ℝ (Fin d)) : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) :=
    ⟨resLin ξ, (resLin ξ).continuous_of_finiteDimensional⟩
  let P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun ξ ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (resCLM ξ)
  have hP_inner : ∀ ξ η : EuclideanSpace ℝ (Fin d),
      inner ℝ (P ξ) η =
        formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode (e ξ).1 (e η).1 -
          formL l₀ lBody (e η).1 := fun ξ η ↦ by
    simp only [P, InnerProductSpace.toDual_symm_apply]
    rfl
  have hP_cont : Continuous P := by
    refine (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp ?_
    refine continuous_clm_apply.mpr fun η ↦ ?_
    change Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode (e ξ).1 (e η).1 -
        formL l₀ lBody (e η).1)
    exact ((continuous_formA_on_discrete μC hc a₀ aBody Vh₀ Vh σn jumpHybrid jumpBody ρ γ₀ h mode
      (e η)).comp e.continuous).sub continuous_const
  rcases hcoer_sphere with ⟨c₀, hc₀_pos, b₀, hcoer⟩
  have he_anti : ∃ K > (0 : ℝ), ∀ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ ≤ K * ‖(e ξ).1‖ := by
    refine ⟨max ‖(e.symm : Wh →L[ℝ] EuclideanSpace ℝ (Fin d))‖ 1,
      lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun ξ ↦ ?_⟩
    simpa [e.symm_apply_apply] using
      ((e.symm : Wh →L[ℝ] EuclideanSpace ℝ (Fin d)).le_opNorm (e ξ)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg (e ξ)))
  obtain ⟨K, hK_pos, hK⟩ := he_anti
  have hnorm_e : ∃ C_e > (0 : ℝ), ∀ ξ : EuclideanSpace ℝ (Fin d), ‖(e ξ).1‖ ≤ C_e * ‖ξ‖ := by
    refine ⟨max ‖(e : EuclideanSpace ℝ (Fin d) →L[ℝ] Wh)‖ 1,
      lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun ξ ↦ ?_⟩
    exact ((e : EuclideanSpace ℝ (Fin d) →L[ℝ] Wh).le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg ξ))
  obtain ⟨C_e, _, hCe⟩ := hnorm_e
  have hP_coer : ∀ ξ : EuclideanSpace ℝ (Fin d),
      (c₀ / K ^ 2) * ‖ξ‖ ^ 2 - (max b₀ 0 * C_e) * ‖ξ‖ ≤ inner ℝ (P ξ) ξ := by
    intro ξ
    rw [hP_inner ξ ξ]
    have h1 := hcoer (e ξ).1 (e ξ).2
    have h2 : (c₀ / K ^ 2) * ‖ξ‖ ^ 2 ≤ c₀ * ‖(e ξ).1‖ ^ 2 := by
      have hsq : ‖ξ‖ ^ 2 ≤ K ^ 2 * ‖(e ξ).1‖ ^ 2 := by
        calc
          ‖ξ‖ ^ 2 ≤ (K * ‖(e ξ).1‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hK ξ) 2
          _ = K ^ 2 * ‖(e ξ).1‖ ^ 2 := by ring
      calc
        (c₀ / K ^ 2) * ‖ξ‖ ^ 2 ≤ (c₀ / K ^ 2) * (K ^ 2 * ‖(e ξ).1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (div_nonneg hc₀_pos.le (sq_nonneg K))
        _ = c₀ * ‖(e ξ).1‖ ^ 2 := by field_simp [hK_pos.ne']
    have h3 : b₀ * ‖(e ξ).1‖ ≤ (max b₀ 0 * C_e) * ‖ξ‖ := by
      calc
        b₀ * ‖(e ξ).1‖ ≤ max b₀ 0 * ‖(e ξ).1‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ ≤ max b₀ 0 * (C_e * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (hCe ξ) (le_max_right _ _)
        _ = (max b₀ 0 * C_e) * ‖ξ‖ := by ring
    linarith
  let k := max 0 ((max b₀ 0 * C_e) / (c₀ / K ^ 2)) + 1
  have hk : max 0 ((max b₀ 0 * C_e) / (c₀ / K ^ 2)) < k := lt_add_one _
  have hc_pos : 0 < c₀ / K ^ 2 := div_pos hc₀_pos (sq_pos_of_pos hK_pos)
  obtain ⟨ξ₀, _, hPξ₀⟩ := exists_zero_of_quadratic_inner_lower_bound hP_cont hc_pos hk hP_coer
  refine ⟨e ξ₀, fun v ↦ ?_⟩
  have h0 := hP_inner ξ₀ (e.symm v)
  rw [hPξ₀, inner_zero_left, e.apply_symm_apply] at h0
  exact sub_eq_zero.mp h0.symm

private theorem existsUnique_discrete_solution_aux (hc : HybridCase)
    (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ) (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    [FiniteDimensional ℝ Vh₀] [∀ i, FiniteDimensional ℝ (Vh i)]
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ C₁ α_coer : ℝ}
    (hγ : 0 < γ₀) (hC₁ : C₁ < γ₀) (hα : 0 < α_coer)
    {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i) (mode : Fin 2 → ConstraintMode)
    (ha₀_coer : hc = .case2 → ∀ v₀ : V₀, α_coer * ‖v₀‖ ^ 2 ≤ a₀ v₀ v₀)
    (haBody_coer : ∀ i (w : V i), α_coer * ‖w‖ ^ 2 ≤ aBody i w w)
    (hinv : ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
      stressSeminormSq μC σn γ₀ h w ≤ C₁ * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody w)
    (hcoer_sphere : ∃ c₀ > 0, ∃ b₀ : ℝ,
      ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
        c₀ * ‖w‖ ^ 2 - b₀ * ‖w‖ ≤
          formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode w w - formL l₀ lBody w)
    (huniq_zero : ∀ u v : ProductDisp V₀ V,
      u ∈ discreteProductSubmodule Vh₀ Vh → v ∈ discreteProductSubmodule Vh₀ Vh →
      activeEnergyNormSq hc a₀ aBody (u - v) = 0 →
      (∀ i : Fin 2,
        nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u =
          nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v) →
      u = v) :
    ∃! u_h : discreteProductSubmodule Vh₀ Vh,
      (∀ v : discreteProductSubmodule Vh₀ Vh,
        formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h.1 v.1 =
          formL l₀ lBody v.1) := by
  obtain ⟨u₀, hu₀_sol⟩ := exists_discrete_solution_of_coercive μC hc a₀ aBody l₀ lBody Vh₀ Vh σn
    jumpHybrid jumpBody ρ γ₀ h mode hcoer_sphere
  refine ⟨u₀, hu₀_sol, fun u_h hu_sol ↦ ?_⟩
  have ha₀_nn : hc = .case2 → ∀ u : V₀, 0 ≤ a₀ u u := fun hcase u ↦
    le_trans (mul_nonneg hα.le (sq_nonneg _)) (ha₀_coer hcase u)
  have haB_nn : ∀ i u, 0 ≤ aBody i u u := fun i u ↦
    le_trans (mul_nonneg hα.le (sq_nonneg _)) (haBody_coer i u)
  have h1c : 0 < 1 - C₁ * γ₀⁻¹ := by
    have hlt : C₁ * γ₀⁻¹ < 1 := by
      calc
        C₁ * γ₀⁻¹ < γ₀ * γ₀⁻¹ := mul_lt_mul_of_pos_right hC₁ (inv_pos.mpr hγ)
        _ = 1 := mul_inv_cancel₀ hγ.ne'
    linarith
  have hmono := formA_monotone_on_discrete μC hc a₀ aBody Vh₀ Vh σn jumpHybrid jumpBody ρ
    hγ hh mode hC₁.le ha₀_nn haB_nn hinv u_h.2 u₀.2
  have hsol1 : formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h.1 (u_h.1 - u₀.1) =
      formL l₀ lBody (u_h.1 - u₀.1) := hu_sol (u_h - u₀)
  have hsol2 : formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u₀.1 (u_h.1 - u₀.1) =
      formL l₀ lBody (u_h.1 - u₀.1) := hu₀_sol (u_h - u₀)
  have hle0 :
      (1 - C₁ * γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody (u_h.1 - u₀.1) +
          ∑ i : Fin 2,
            γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
              (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h.1 -
                nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u₀.1) ≤
        0 := by
    linarith
  have ha_ge0 : 0 ≤ (1 - C₁ * γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody (u_h.1 - u₀.1) :=
    mul_nonneg h1c.le (activeEnergyNormSq_nonneg hc a₀ aBody ha₀_nn haB_nn _)
  have hb_ge0 : 0 ≤ ∑ i : Fin 2,
      γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
        (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h.1 -
          nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u₀.1) :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (inv_nonneg.mpr hγ.le) (meshBoundaryNormSq_nonneg (hh i).le _ _)
  have ha0 : activeEnergyNormSq hc a₀ aBody (u_h.1 - u₀.1) = 0 := by
    have hm0 : (1 - C₁ * γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody (u_h.1 - u₀.1) = 0 := by
      linarith
    exact (mul_eq_zero.mp hm0).resolve_left h1c.ne'
  have hS0 : ∀ i : Fin 2,
      nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h.1 =
        nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u₀.1 := by
    intro i
    have hsum0 : ∑ j : Fin 2,
        γ₀⁻¹ * meshBoundaryNormSq (h j) (-(1 / 2))
          (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode j u_h.1 -
            nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode j u₀.1) = 0 := by
      linarith
    have hi0 : γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
        (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h.1 -
          nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u₀.1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (inv_nonneg.mpr hγ.le) (meshBoundaryNormSq_nonneg (hh j).le _ _)).mp
        hsum0 i (Finset.mem_univ i)
    rw [meshBoundaryNormSq_neg_half] at hi0
    have hmul_ne : γ₀⁻¹ * h i ≠ 0 := mul_ne_zero (inv_ne_zero hγ.ne') (hh i).ne'
    have hnorm0 : ‖nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h.1 -
        nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u₀.1‖ = 0 := by
      have hsq0 : ‖nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h.1 -
          nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u₀.1‖ ^ 2 = 0 :=
        (mul_eq_zero.mp (by linear_combination hi0)).resolve_left hmul_ne
      exact sq_eq_zero_iff.mp hsq0
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  exact Subtype.ext (huniq_zero u_h.1 u₀.1 u_h.2 u₀.2 ha0 hS0)

/-- Discrete well-posedness in Case 2 (`I_a = {0, 1, 2}`): existence, uniqueness, and stability
of the discrete solution `u_h ∈ W_h` solving `A(u_h, v) = l(v) ∀ v ∈ W_h`. -/
theorem existsUnique_discrete_solution_case2
    (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ) (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    [FiniteDimensional ℝ Vh₀] [∀ i, FiniteDimensional ℝ (Vh i)]
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ C₁ α_coer : ℝ}
    (hγ : 0 < γ₀) (hC₁ : C₁ < γ₀) (hα : 0 < α_coer)
    {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i) (mode : Fin 2 → ConstraintMode)
    (ha₀_coer : ∀ v₀ : V₀, α_coer * ‖v₀‖ ^ 2 ≤ a₀ v₀ v₀)
    (haBody_coer : ∀ i (w : V i), α_coer * ‖w‖ ^ 2 ≤ aBody i w w)
    (hinv : ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
      stressSeminormSq μC σn γ₀ h w ≤ C₁ * γ₀⁻¹ * activeEnergyNormSq .case2 a₀ aBody w) :
    (∃! u_h : discreteProductSubmodule Vh₀ Vh,
      ∀ v : discreteProductSubmodule Vh₀ Vh,
        formA μC .case2 a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h.1 v.1 =
          formL l₀ lBody v.1) ∧
    (∀ u_h : discreteProductSubmodule Vh₀ Vh,
      (∀ v : discreteProductSubmodule Vh₀ Vh,
        formA μC .case2 a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h.1 v.1 =
          formL l₀ lBody v.1) →
      activeEnergyNormSq .case2 a₀ aBody u_h.1 +
          ∑ i : Fin 2,
            γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
              (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h.1 -
                nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) ≤
        max (1 - C₁ * γ₀⁻¹)⁻¹ 1 * max (α_coer⁻¹ * (1 - C₁ * γ₀⁻¹)⁻¹) 1 *
          (activeDualNormSq .case2 l₀ lBody +
            ∑ i : Fin 2,
              γ₀⁻¹ * h i *
                ‖nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0‖ ^ 2)) := by
  let Wh := discreteProductSubmodule Vh₀ Vh
  have h1c : 0 < 1 - C₁ * γ₀⁻¹ := by
    have hlt : C₁ * γ₀⁻¹ < 1 := by
      calc
        C₁ * γ₀⁻¹ < γ₀ * γ₀⁻¹ := mul_lt_mul_of_pos_right hC₁ (inv_pos.mpr hγ)
        _ = 1 := mul_inv_cancel₀ hγ.ne'
    linarith
  have hcoer_sphere : ∃ c₀ > 0, ∃ b₀ : ℝ,
      ∀ w ∈ Wh,
        c₀ * ‖w‖ ^ 2 - b₀ * ‖w‖ ≤
          formA μC .case2 a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode w w - formL l₀ lBody w := by
    let φlin : Wh →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ formL l₀ lBody w.1 - formB μC σn jumpHybrid jumpBody ρ γ₀ h mode 0 w.1
        map_add' := fun w₁ w₂ ↦ by
          simp only [Submodule.coe_add, formL_add, formB_add_right]; ring
        map_smul' := fun c w ↦ by
          simp only [SetLike.val_smul, formL_smul, formB_smul_right, smul_eq_mul, RingHom.id_apply]
          ring }
    let φclm : StrongDual ℝ Wh := ⟨φlin, φlin.continuous_of_finiteDimensional⟩
    refine ⟨(1 - C₁ * γ₀⁻¹) * α_coer, mul_pos h1c hα, ‖φclm‖, fun w hw ↦ ?_⟩
    have ha_norm : α_coer * ‖w‖ ^ 2 ≤ activeEnergyNormSq .case2 a₀ aBody w := by
      have hsq : ‖w‖ ^ 2 = ‖w.fst‖ ^ 2 + ∑ i : Fin 2, ‖w.snd i‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        congr 1
        rw [PiLp.norm_sq_eq_of_L2]
      rw [hsq, activeEnergyNormSq_def, activeFormA_case2, mul_add, Finset.mul_sum]
      exact add_le_add (ha₀_coer w.fst) (Finset.sum_le_sum fun i _ ↦ haBody_coer i (w.snd i))
    have hca : (1 - C₁ * γ₀⁻¹) * (α_coer * ‖w‖ ^ 2) ≤
        activeEnergyNormSq .case2 a₀ aBody w - stressSeminormSq μC σn γ₀ h w :=
      (mul_le_mul_of_nonneg_left ha_norm h1c.le).trans (by linarith [hinv w hw])
    have hsum_b_nn : 0 ≤ ∑ i : Fin 2,
        γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
          (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i w -
            nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (inv_nonneg.mpr hγ.le) (meshBoundaryNormSq_nonneg (hh i).le _ _)
    have hlin_le : formL l₀ lBody w - formB μC σn jumpHybrid jumpBody ρ γ₀ h mode 0 w ≤
        ‖φclm‖ * ‖w‖ := by
      have hle := φclm.le_opNorm ⟨w, hw⟩
      rw [Real.norm_eq_abs] at hle
      exact (le_abs_self _).trans hle
    have hmono := formB_monotonicity μC σn jumpHybrid jumpBody ρ hγ hh mode w 0
    rw [sub_zero] at hmono
    rw [formA_def]
    change (1 - C₁ * γ₀⁻¹) * α_coer * ‖w‖ ^ 2 - ‖φclm‖ * ‖w‖ ≤
      activeEnergyNormSq .case2 a₀ aBody w + formB μC σn jumpHybrid jumpBody ρ γ₀ h mode w w -
        stressSeminormSq μC σn γ₀ h w - formL l₀ lBody w
    linarith [hca, hmono, hsum_b_nn, hlin_le]
  have huniq : ∀ u v : ProductDisp V₀ V,
      u ∈ Wh → v ∈ Wh → activeEnergyNormSq .case2 a₀ aBody (u - v) = 0 →
      (∀ i : Fin 2,
        nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u =
          nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v) →
      u = v := by
    intro u v _ _ ha0 _
    have hnorm : α_coer * (‖(u - v).fst‖ ^ 2 + ∑ i : Fin 2, ‖(u - v).snd i‖ ^ 2) ≤
        activeEnergyNormSq .case2 a₀ aBody (u - v) := by
      rw [activeEnergyNormSq_def, activeFormA_case2, mul_add, Finset.mul_sum]
      exact add_le_add (ha₀_coer _) (Finset.sum_le_sum fun i _ ↦ haBody_coer i _)
    rw [ha0] at hnorm
    have hsum_nn : 0 ≤ ‖(u - v).fst‖ ^ 2 + ∑ i : Fin 2, ‖(u - v).snd i‖ ^ 2 := by positivity
    have hle0 : ‖(u - v).fst‖ ^ 2 + ∑ i : Fin 2, ‖(u - v).snd i‖ ^ 2 ≤ 0 := by
      nlinarith
    have hsum0 : ‖(u - v).fst‖ ^ 2 + ∑ i : Fin 2, ‖(u - v).snd i‖ ^ 2 = 0 :=
      le_antisymm hle0 hsum_nn
    have hfst_sq : ‖(u - v).fst‖ ^ 2 = 0 := by
      have h2 : 0 ≤ ∑ i : Fin 2, ‖(u - v).snd i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [sq_nonneg ‖(u - v).fst‖]
    have hfst0 : (u - v).fst = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hfst_sq)
    have hsnd0 : ∀ i : Fin 2, (u - v).snd i = 0 := fun i ↦ by
      have h1 : ∑ j : Fin 2, ‖(u - v).snd j‖ ^ 2 = 0 := by linarith
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp h1 i
        (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
    have huv0 : u - v = 0 := by
      ext i
      · exact hfst0
      · exact hsnd0 i
    exact sub_eq_zero.mp huv0
  refine ⟨existsUnique_discrete_solution_aux μC .case2 a₀ aBody l₀ lBody Vh₀ Vh σn jumpHybrid
    jumpBody ρ hγ hC₁ hα hh mode (fun _ ↦ ha₀_coer) haBody_coer hinv hcoer_sphere
    huniq, fun u_h hsol ↦ discrete_stability_estimate μC .case2 a₀ aBody l₀ lBody Vh₀ Vh σn
    jumpHybrid jumpBody ρ hγ hC₁ hα hh mode (fun hc ↦ by cases hc) (fun _ ↦ ha₀_coer)
    haBody_coer hinv u_h.2 fun v hv ↦ hsol ⟨v, hv⟩⟩

private theorem nitscheStressDeriv_eq_zero_imp_eq_zero_case1
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    {γ₀ : ℝ} (hγ : 0 < γ₀) {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i) (i₀ : Fin 2)
    (hinj₀ : ∀ v₀ ∈ Vh₀, jumpHybrid i₀ v₀ = 0 → v₀ = 0)
    {w : ProductDisp V₀ V} (hw : w ∈ discreteProductSubmodule Vh₀ Vh)
    (hsnd0 : ∀ i : Fin 2, w.snd i = 0)
    (hDS0 : nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i₀ w = 0) :
    w = 0 := by
  have hσ0 : σn i₀ (w.snd i₀) = 0 := by rw [hsnd0 i₀, map_zero]
  have hj0 : jumpBody i₀ (w.snd i₀) = 0 := by rw [hsnd0 i₀, map_zero]
  rw [nitscheStressDeriv_def, hσ0, zero_sub, neg_eq_zero, jumpDisp_def, hj0, sub_zero,
    smul_eq_zero] at hDS0
  have hpen_ne : nitschePenalty γ₀ (h i₀) ≠ 0 :=
    mul_ne_zero hγ.ne' (inv_ne_zero (hh i₀).ne')
  have hjh0 : jumpHybrid i₀ w.fst = 0 := hDS0.resolve_left hpen_ne
  have hfst0 : w.fst = 0 := hinj₀ w.fst hw.1 hjh0
  ext i
  · exact hfst0
  · exact hsnd0 i

private theorem case1_norm_sq_le_body_and_stressDeriv
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    [FiniteDimensional ℝ Vh₀] [∀ i, FiniteDimensional ℝ (Vh i)]
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    {γ₀ : ℝ} (hγ : 0 < γ₀) {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i) (i₀ : Fin 2)
    (hinj₀ : ∀ v₀ ∈ Vh₀, jumpHybrid i₀ v₀ = 0 → v₀ = 0) :
    ∃ C_Φ > (0 : ℝ), ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
      ‖w‖ ^ 2 ≤ C_Φ ^ 2 *
        ((∑ i : Fin 2, ‖w.snd i‖ ^ 2) +
          ‖nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i₀ w‖ ^ 2) := by
  let Wh := discreteProductSubmodule Vh₀ Vh
  let Φlin : Wh →ₗ[ℝ] WithLp 2 (PiLp 2 V × Lp ℝ 2 (μC i₀)) :=
    { toFun := fun w ↦
        WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ w.1.snd i),
          nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i₀ w.1)
      map_add' := fun w₁ w₂ ↦ by
        apply WithLp.ofLp_injective 2
        ext i <;> simp [map_add]
      map_smul' := fun c w ↦ by
        apply WithLp.ofLp_injective 2
        ext i <;> simp [map_smul] }
  have hΦ_inj : Function.Injective Φlin := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hpair := congrArg WithLp.ofLp hw
    have hsnd : ∀ i : Fin 2, w.1.snd i = 0 := fun i ↦ by
      have h1 := congrArg (fun p : PiLp 2 V × Lp ℝ 2 (μC i₀) ↦ p.1.ofLp i) hpair
      simpa [Φlin] using h1
    have hDS : nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i₀ w.1 = 0 := by
      have h2 := congrArg Prod.snd hpair
      simpa [Φlin] using h2
    exact Subtype.ext (nitscheStressDeriv_eq_zero_imp_eq_zero_case1 μC Vh₀ Vh σn jumpHybrid
      jumpBody hγ hh i₀ hinj₀ w.2 hsnd hDS)
  let R := LinearMap.range Φlin
  have hinv_cont : Continuous (LinearEquiv.ofInjective Φlin hΦ_inj).symm :=
    (LinearEquiv.ofInjective Φlin hΦ_inj).symm.toLinearMap.continuous_of_finiteDimensional
  let invCLM : R →L[ℝ] Wh := ⟨(LinearEquiv.ofInjective Φlin hΦ_inj).symm, hinv_cont⟩
  refine ⟨max ‖invCLM‖ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun w hw ↦ ?_⟩
  have hw_eq : (⟨w, hw⟩ : Wh) = invCLM ⟨Φlin ⟨w, hw⟩, LinearMap.mem_range_self Φlin ⟨w, hw⟩⟩ := by
    change (⟨w, hw⟩ : Wh) = (LinearEquiv.ofInjective Φlin hΦ_inj).symm
      ⟨Φlin ⟨w, hw⟩, LinearMap.mem_range_self Φlin ⟨w, hw⟩⟩
    exact ((LinearEquiv.ofInjective Φlin hΦ_inj).symm_apply_apply ⟨w, hw⟩).symm
  have hle : ‖w‖ ≤ max ‖invCLM‖ 1 * ‖Φlin ⟨w, hw⟩‖ := by
    calc
      ‖w‖ = ‖(⟨w, hw⟩ : Wh)‖ := rfl
      _ = ‖invCLM ⟨Φlin ⟨w, hw⟩, LinearMap.mem_range_self Φlin ⟨w, hw⟩⟩‖ := congrArg norm hw_eq
      _ ≤ ‖invCLM‖ * ‖(⟨Φlin ⟨w, hw⟩, LinearMap.mem_range_self Φlin ⟨w, hw⟩⟩ : R)‖ :=
        invCLM.le_opNorm _
      _ ≤ max ‖invCLM‖ 1 * ‖Φlin ⟨w, hw⟩‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hΦ_sq : ‖Φlin ⟨w, hw⟩‖ ^ 2 =
      (∑ i : Fin 2, ‖w.snd i‖ ^ 2) +
        ‖nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i₀ w‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    congr 1
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [← hΦ_sq]
  calc
    ‖w‖ ^ 2 ≤ (max ‖invCLM‖ 1 * ‖Φlin ⟨w, hw⟩‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = max ‖invCLM‖ 1 ^ 2 * ‖Φlin ⟨w, hw⟩‖ ^ 2 := by ring

private theorem formA_case1_quadratic_coercive
    (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ) (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    [FiniteDimensional ℝ Vh₀] [∀ i, FiniteDimensional ℝ (Vh i)]
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ C₁ α_coer : ℝ}
    (hγ : 0 < γ₀) (hC₁ : C₁ < γ₀) (hα : 0 < α_coer)
    {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i) (mode : Fin 2 → ConstraintMode)
    (i₀ : Fin 2) (hmode_eq : mode i₀ = .equality)
    (hinj₀ : ∀ v₀ ∈ Vh₀, jumpHybrid i₀ v₀ = 0 → v₀ = 0)
    (haBody_coer : ∀ i (w : V i), α_coer * ‖w‖ ^ 2 ≤ aBody i w w)
    (hinv : ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
      stressSeminormSq μC σn γ₀ h w ≤ C₁ * γ₀⁻¹ * activeEnergyNormSq .case1 a₀ aBody w) :
    ∃ c₀ > 0, ∃ b₀ : ℝ,
      ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
        c₀ * ‖w‖ ^ 2 - b₀ * ‖w‖ ≤
          formA μC .case1 a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode w w -
            formL (0 : StrongDual ℝ V₀) lBody w := by
  let Wh := discreteProductSubmodule Vh₀ Vh
  have h1c : 0 < 1 - C₁ * γ₀⁻¹ := by
    have hlt : C₁ * γ₀⁻¹ < 1 := by
      calc
        C₁ * γ₀⁻¹ < γ₀ * γ₀⁻¹ := mul_lt_mul_of_pos_right hC₁ (inv_pos.mpr hγ)
        _ = 1 := mul_inv_cancel₀ hγ.ne'
    linarith
  obtain ⟨C_Φ, hCΦ_pos, hCΦ_sq⟩ := case1_norm_sq_le_body_and_stressDeriv μC Vh₀ Vh σn jumpHybrid
    jumpBody hγ hh i₀ hinj₀
  let φlin : Wh →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦
        formL (0 : StrongDual ℝ V₀) lBody w.1 -
          formB μC σn jumpHybrid jumpBody ρ γ₀ h mode 0 w.1
      map_add' := fun w₁ w₂ ↦ by
        simp only [Submodule.coe_add, formL_add, formB_add_right]; ring
      map_smul' := fun c w ↦ by
        simp only [SetLike.val_smul, formL_smul, formB_smul_right, smul_eq_mul, RingHom.id_apply]
        ring }
  let φclm : StrongDual ℝ Wh := ⟨φlin, φlin.continuous_of_finiteDimensional⟩
  let κ : ℝ := min ((1 - C₁ * γ₀⁻¹) * α_coer) (γ₀⁻¹ * h i₀)
  have hκ_pos : 0 < κ := lt_min (mul_pos h1c hα) (mul_pos (inv_pos.mpr hγ) (hh i₀))
  refine ⟨κ / C_Φ ^ 2, div_pos hκ_pos (sq_pos_of_pos hCΦ_pos), ‖φclm‖, fun w hw ↦ ?_⟩
  have hbody_norm : α_coer * (∑ i : Fin 2, ‖w.snd i‖ ^ 2) ≤
      activeEnergyNormSq .case1 a₀ aBody w := by
    rw [activeEnergyNormSq_def, activeFormA_case1, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ haBody_coer i (w.snd i)
  have hDS_eq :
      ‖nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i₀ w‖ ^ 2 =
        ‖nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i₀ w -
          nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i₀ 0‖ ^ 2 := by
    rw [nitscheStressOp_equality_eq_add μC σn jumpHybrid jumpBody ρ γ₀ h mode hmode_eq w,
      add_sub_cancel_left]
  have hi₀_le : γ₀⁻¹ * h i₀ *
        ‖nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i₀ w‖ ^ 2 ≤
      ∑ i : Fin 2,
        γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
          (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i w -
            nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) := by
    rw [hDS_eq, mul_assoc, ← meshBoundaryNormSq_neg_half (h i₀)]
    exact Finset.single_le_sum
      (f := fun i : Fin 2 ↦
        γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
          (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i w -
            nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0))
      (fun i _ ↦ mul_nonneg (inv_nonneg.mpr hγ.le) (meshBoundaryNormSq_nonneg (hh i).le _ _))
      (Finset.mem_univ i₀)
  have hκ_le : (κ / C_Φ ^ 2) * ‖w‖ ^ 2 ≤
      κ * ((∑ i : Fin 2, ‖w.snd i‖ ^ 2) +
        ‖nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i₀ w‖ ^ 2) := by
    calc
      (κ / C_Φ ^ 2) * ‖w‖ ^ 2 ≤
          (κ / C_Φ ^ 2) * (C_Φ ^ 2 * ((∑ i : Fin 2, ‖w.snd i‖ ^ 2) +
            ‖nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i₀ w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hCΦ_sq w hw) (div_nonneg hκ_pos.le (sq_nonneg C_Φ))
      _ = κ * ((∑ i : Fin 2, ‖w.snd i‖ ^ 2) +
          ‖nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i₀ w‖ ^ 2) := by
        field_simp [hCΦ_pos.ne']
  have hκ_split : κ * ((∑ i : Fin 2, ‖w.snd i‖ ^ 2) +
        ‖nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i₀ w‖ ^ 2) ≤
      (1 - C₁ * γ₀⁻¹) * (α_coer * ∑ i : Fin 2, ‖w.snd i‖ ^ 2) +
        γ₀⁻¹ * h i₀ * ‖nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i₀ w‖ ^ 2 := by
    have h1 : κ * ∑ i : Fin 2, ‖w.snd i‖ ^ 2 ≤
        (1 - C₁ * γ₀⁻¹) * (α_coer * ∑ i : Fin 2, ‖w.snd i‖ ^ 2) := by
      calc
        κ * ∑ i : Fin 2, ‖w.snd i‖ ^ 2 ≤
            ((1 - C₁ * γ₀⁻¹) * α_coer) * ∑ i : Fin 2, ‖w.snd i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = (1 - C₁ * γ₀⁻¹) * (α_coer * ∑ i : Fin 2, ‖w.snd i‖ ^ 2) := by ring
    have h2 : κ * ‖nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i₀ w‖ ^ 2 ≤
        γ₀⁻¹ * h i₀ * ‖nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i₀ w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    rw [mul_add]
    exact add_le_add h1 h2
  have hca : (1 - C₁ * γ₀⁻¹) * (α_coer * ∑ i : Fin 2, ‖w.snd i‖ ^ 2) ≤
      activeEnergyNormSq .case1 a₀ aBody w - stressSeminormSq μC σn γ₀ h w :=
    (mul_le_mul_of_nonneg_left hbody_norm h1c.le).trans (by linarith [hinv w hw])
  have hmono := formB_monotonicity μC σn jumpHybrid jumpBody ρ hγ hh mode w 0
  rw [sub_zero] at hmono
  have hlin_le : formL (0 : StrongDual ℝ V₀) lBody w -
      formB μC σn jumpHybrid jumpBody ρ γ₀ h mode 0 w ≤ ‖φclm‖ * ‖w‖ := by
    have hle := φclm.le_opNorm ⟨w, hw⟩
    rw [Real.norm_eq_abs] at hle
    exact (le_abs_self _).trans hle
  rw [formA_def]
  change (κ / C_Φ ^ 2) * ‖w‖ ^ 2 - ‖φclm‖ * ‖w‖ ≤
    activeEnergyNormSq .case1 a₀ aBody w + formB μC σn jumpHybrid jumpBody ρ γ₀ h mode w w -
      stressSeminormSq μC σn γ₀ h w - formL (0 : StrongDual ℝ V₀) lBody w
  linarith [hκ_le, hκ_split, hca, hi₀_le, hmono, hlin_le]

/-- Discrete well-posedness in Case 1 (`I_a = {1, 2}`): existence, uniqueness, and stability of
the discrete solution `u_h ∈ W_h` when `l₀ = 0` and at least one interface `i₀` carries an
equality constraint with injective hybrid jump map `jumpHybrid i₀` on `Vh₀`. -/
theorem existsUnique_discrete_solution_case1
    (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ) (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    [FiniteDimensional ℝ Vh₀] [∀ i, FiniteDimensional ℝ (Vh i)]
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ C₁ α_coer : ℝ}
    (hγ : 0 < γ₀) (hC₁ : C₁ < γ₀) (hα : 0 < α_coer)
    {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i) (mode : Fin 2 → ConstraintMode)
    (i₀ : Fin 2) (hmode_eq : mode i₀ = .equality)
    (hinj₀ : ∀ v₀ ∈ Vh₀, jumpHybrid i₀ v₀ = 0 → v₀ = 0)
    (haBody_coer : ∀ i (w : V i), α_coer * ‖w‖ ^ 2 ≤ aBody i w w)
    (hinv : ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
      stressSeminormSq μC σn γ₀ h w ≤ C₁ * γ₀⁻¹ * activeEnergyNormSq .case1 a₀ aBody w) :
    (∃! u_h : discreteProductSubmodule Vh₀ Vh,
      ∀ v : discreteProductSubmodule Vh₀ Vh,
        formA μC .case1 a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h.1 v.1 =
          formL (0 : StrongDual ℝ V₀) lBody v.1) ∧
    (∀ u_h : discreteProductSubmodule Vh₀ Vh,
      (∀ v : discreteProductSubmodule Vh₀ Vh,
        formA μC .case1 a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h.1 v.1 =
          formL (0 : StrongDual ℝ V₀) lBody v.1) →
      activeEnergyNormSq .case1 a₀ aBody u_h.1 +
          ∑ i : Fin 2,
            γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
              (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h.1 -
                nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) ≤
        max (1 - C₁ * γ₀⁻¹)⁻¹ 1 * max (α_coer⁻¹ * (1 - C₁ * γ₀⁻¹)⁻¹) 1 *
          (activeDualNormSq .case1 (0 : StrongDual ℝ V₀) lBody +
            ∑ i : Fin 2,
              γ₀⁻¹ * h i *
                ‖nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0‖ ^ 2)) := by
  let Wh := discreteProductSubmodule Vh₀ Vh
  have hcoer_sphere := formA_case1_quadratic_coercive μC a₀ aBody lBody Vh₀ Vh σn jumpHybrid
    jumpBody ρ hγ hC₁ hα hh mode i₀ hmode_eq hinj₀ haBody_coer hinv
  have huniq : ∀ u v : ProductDisp V₀ V,
      u ∈ Wh → v ∈ Wh → activeEnergyNormSq .case1 a₀ aBody (u - v) = 0 →
      (∀ i : Fin 2,
        nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u =
          nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v) →
      u = v := by
    intro u v hu hv ha0 hS
    have hnorm : α_coer * ∑ i : Fin 2, ‖(u - v).snd i‖ ^ 2 ≤
        activeEnergyNormSq .case1 a₀ aBody (u - v) := by
      rw [activeEnergyNormSq_def, activeFormA_case1, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ haBody_coer i _
    rw [ha0] at hnorm
    have hsum_nn : 0 ≤ ∑ i : Fin 2, ‖(u - v).snd i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hle0 : ∑ i : Fin 2, ‖(u - v).snd i‖ ^ 2 ≤ 0 := by nlinarith
    have hsum0 : ∑ i : Fin 2, ‖(u - v).snd i‖ ^ 2 = 0 := le_antisymm hle0 hsum_nn
    have hsnd0 : ∀ i : Fin 2, (u - v).snd i = 0 := fun i ↦ by
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hsum0 i
        (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    have hSi0 : nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i₀ (u - v) = 0 := by
      have hsub : nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i₀ u -
          nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i₀ v = 0 :=
        sub_eq_zero.mpr (hS i₀)
      simpa [nitscheStressOp_def, hmode_eq, lpConstraintOp_equality,
        nitscheNormalStress_sub_eq_deriv] using hsub
    exact sub_eq_zero.mp (nitscheStressDeriv_eq_zero_imp_eq_zero_case1 μC Vh₀ Vh σn jumpHybrid
      jumpBody hγ hh i₀ hinj₀ (Wh.sub_mem hu hv) hsnd0 hSi0)
  refine ⟨existsUnique_discrete_solution_aux μC .case1 a₀ aBody 0 lBody Vh₀ Vh σn jumpHybrid
    jumpBody ρ hγ hC₁ hα hh mode (fun hc ↦ by cases hc) haBody_coer hinv hcoer_sphere huniq,
    fun u_h hsol ↦ discrete_stability_estimate μC .case1 a₀ aBody 0 lBody Vh₀ Vh σn jumpHybrid
      jumpBody ρ hγ hC₁ hα hh mode (fun _ ↦ rfl) (fun hc ↦ by cases hc) haBody_coer hinv u_h.2
      fun v hv ↦ hsol ⟨v, hv⟩⟩

/-- Combined discrete existence, uniqueness, and stability covering both `HybridCase.case1` and
`HybridCase.case2` uniformly. -/
theorem existsUnique_discrete_solution_and_stability (hc : HybridCase)
    (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ) (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    [FiniteDimensional ℝ Vh₀] [∀ i, FiniteDimensional ℝ (Vh i)]
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ C₁ α_coer : ℝ}
    (hγ : 0 < γ₀) (hC₁ : C₁ < γ₀) (hα : 0 < α_coer)
    {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i) (mode : Fin 2 → ConstraintMode)
    (hl₀_case1 : hc = .case1 → l₀ = 0)
    (hcase1_eq : hc = .case1 →
      ∃ i₀ : Fin 2, mode i₀ = .equality ∧ ∀ v₀ ∈ Vh₀, jumpHybrid i₀ v₀ = 0 → v₀ = 0)
    (ha₀_coer : hc = .case2 → ∀ v₀ : V₀, α_coer * ‖v₀‖ ^ 2 ≤ a₀ v₀ v₀)
    (haBody_coer : ∀ i (w : V i), α_coer * ‖w‖ ^ 2 ≤ aBody i w w)
    (hinv : ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
      stressSeminormSq μC σn γ₀ h w ≤ C₁ * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody w) :
    (∃! u_h : discreteProductSubmodule Vh₀ Vh,
      ∀ v : discreteProductSubmodule Vh₀ Vh,
        formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h.1 v.1 =
          formL l₀ lBody v.1) ∧
    (∀ u_h : discreteProductSubmodule Vh₀ Vh,
      (∀ v : discreteProductSubmodule Vh₀ Vh,
        formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h.1 v.1 =
          formL l₀ lBody v.1) →
      activeEnergyNormSq hc a₀ aBody u_h.1 +
          ∑ i : Fin 2,
            γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
              (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h.1 -
                nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0) ≤
        max (1 - C₁ * γ₀⁻¹)⁻¹ 1 * max (α_coer⁻¹ * (1 - C₁ * γ₀⁻¹)⁻¹) 1 *
          (activeDualNormSq hc l₀ lBody +
            ∑ i : Fin 2,
              γ₀⁻¹ * h i *
                ‖nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0‖ ^ 2)) := by
  cases hc
  · obtain ⟨i₀, hmode_eq, hinj₀⟩ := hcase1_eq rfl
    simpa [hl₀_case1 rfl] using
      existsUnique_discrete_solution_case1 μC a₀ aBody lBody Vh₀ Vh σn jumpHybrid jumpBody ρ hγ
        hC₁ hα hh mode i₀ hmode_eq hinj₀ haBody_coer hinv
  · exact existsUnique_discrete_solution_case2 μC a₀ aBody l₀ lBody Vh₀ Vh σn jumpHybrid jumpBody
      ρ hγ hC₁ hα hh mode (ha₀_coer rfl) haBody_coer hinv

/-! ### 2. Best Approximation Estimate -/

private theorem formB_sub_young_bound
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ : ℝ} (hγ : 0 < γ₀)
    {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i) (mode : Fin 2 → ConstraintMode)
    (u u_h θ : ProductDisp V₀ V) :
    formB μC σn jumpHybrid jumpBody ρ γ₀ h mode u θ -
        formB μC σn jumpHybrid jumpBody ρ γ₀ h mode u_h θ ≤
      (1 / 2 : ℝ) *
          ∑ i : Fin 2,
            γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
              (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u -
                nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h) +
        (1 / 2 : ℝ) *
          ∑ i : Fin 2,
            γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
              (nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i θ) := by
  have h1 := (le_abs_self _).trans
    (abs_formB_sub_le μC σn jumpHybrid jumpBody ρ hγ hh mode u u_h θ)
  refine h1.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set A_i := meshBoundaryNorm (h i) (-1 / 2)
    (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u -
      nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h)
  set B_i := meshBoundaryNorm (h i) (-1 / 2)
    (nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i θ)
  have hAi : A_i ^ 2 = meshBoundaryNormSq (h i) (-(1 / 2))
      (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u -
        nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h) := by
    simpa [A_i, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring] using
      meshBoundaryNorm_sq (hh i).le (-(1 / 2))
        (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u -
          nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h)
  have hBi : B_i ^ 2 = meshBoundaryNormSq (h i) (-(1 / 2))
      (nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i θ) := by
    simpa [B_i, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring] using
      meshBoundaryNorm_sq (hh i).le (-(1 / 2))
        (nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i θ)
  have hy : γ₀⁻¹ * A_i * B_i ≤
      (1 / 2 : ℝ) * (γ₀⁻¹ * A_i ^ 2) + (1 / 2 : ℝ) * (γ₀⁻¹ * B_i ^ 2) := by
    have hpos : 0 ≤ γ₀⁻¹ := inv_nonneg.mpr hγ.le
    nlinarith [sq_nonneg (A_i - B_i)]
  rw [← hAi, ← hBi]
  exact hy

private theorem nitscheStressDeriv_boundary_bound
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    {γ₀ : ℝ} (hγ : 0 < γ₀) {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i)
    (θ : ProductDisp V₀ V) :
    stressSeminormSq μC σn γ₀ h θ ≤
        ∑ i : Fin 2,
          (γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i (θ.snd i)) +
            γ₀ * meshBoundaryNormSq (h i) (1 / 2)
              (jumpDisp μC jumpHybrid jumpBody i θ)) ∧
      ∑ i : Fin 2,
          γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i θ) ≤
        2 * ∑ i : Fin 2,
          (γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i (θ.snd i)) +
            γ₀ * meshBoundaryNormSq (h i) (1 / 2)
              (jumpDisp μC jumpHybrid jumpBody i θ)) := by
  refine ⟨?_, ?_⟩
  · rw [stressSeminormSq_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnn : 0 ≤ γ₀ * meshBoundaryNormSq (h i) (1 / 2)
        (jumpDisp μC jumpHybrid jumpBody i θ) :=
      mul_nonneg hγ.le (meshBoundaryNormSq_nonneg (hh i).le _ _)
    linarith
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [nitscheStressDeriv_def, meshBoundaryNormSq_neg_half, meshBoundaryNormSq_neg_half,
      meshBoundaryNormSq_half, nitschePenalty_def]
    have hnorm_sub :
        ‖σn i (θ.snd i) - (γ₀ * (h i)⁻¹) • jumpDisp μC jumpHybrid jumpBody i θ‖ ≤
          ‖σn i (θ.snd i)‖ + (γ₀ * (h i)⁻¹) * ‖jumpDisp μC jumpHybrid jumpBody i θ‖ := by
      calc
        ‖σn i (θ.snd i) - (γ₀ * (h i)⁻¹) • jumpDisp μC jumpHybrid jumpBody i θ‖ ≤
            ‖σn i (θ.snd i)‖ + ‖(γ₀ * (h i)⁻¹) • jumpDisp μC jumpHybrid jumpBody i θ‖ :=
          norm_sub_le _ _
        _ = ‖σn i (θ.snd i)‖ + (γ₀ * (h i)⁻¹) * ‖jumpDisp μC jumpHybrid jumpBody i θ‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hγ (inv_pos.mpr (hh i)))]
    have hsq_sub :
        ‖σn i (θ.snd i) - (γ₀ * (h i)⁻¹) • jumpDisp μC jumpHybrid jumpBody i θ‖ ^ 2 ≤
          2 * ‖σn i (θ.snd i)‖ ^ 2 +
            2 * ((γ₀ * (h i)⁻¹) * ‖jumpDisp μC jumpHybrid jumpBody i θ‖) ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hnorm_sub 2
      have h2 : (‖σn i (θ.snd i)‖ + (γ₀ * (h i)⁻¹) * ‖jumpDisp μC jumpHybrid jumpBody i θ‖) ^ 2 ≤
          2 * ‖σn i (θ.snd i)‖ ^ 2 +
            2 * ((γ₀ * (h i)⁻¹) * ‖jumpDisp μC jumpHybrid jumpBody i θ‖) ^ 2 := by
        nlinarith [sq_nonneg (‖σn i (θ.snd i)‖ -
          (γ₀ * (h i)⁻¹) * ‖jumpDisp μC jumpHybrid jumpBody i θ‖)]
      exact h1.trans h2
    have hmul :
        γ₀⁻¹ * h i * ‖σn i (θ.snd i) - (γ₀ * (h i)⁻¹) • jumpDisp μC jumpHybrid jumpBody i θ‖ ^ 2 ≤
          γ₀⁻¹ * h i * (2 * ‖σn i (θ.snd i)‖ ^ 2 +
            2 * ((γ₀ * (h i)⁻¹) * ‖jumpDisp μC jumpHybrid jumpBody i θ‖) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq_sub (mul_nonneg (inv_nonneg.mpr hγ.le) (hh i).le)
    have hid :
        γ₀⁻¹ * h i * (2 * ‖σn i (θ.snd i)‖ ^ 2 +
            2 * ((γ₀ * (h i)⁻¹) * ‖jumpDisp μC jumpHybrid jumpBody i θ‖) ^ 2) =
          2 * (γ₀⁻¹ * (h i * ‖σn i (θ.snd i)‖ ^ 2) +
            γ₀ * ((h i)⁻¹ * ‖jumpDisp μC jumpHybrid jumpBody i θ‖ ^ 2)) := by
      have hhi : h i ≠ 0 := (hh i).ne'
      have hγi : γ₀ ≠ 0 := hγ.ne'
      field_simp [hhi, hγi]
    linarith

private theorem best_approximation_kickback_bound (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ C_inv : ℝ}
    (hγ : 0 < γ₀) (hC_nn : 0 ≤ C_inv)
    {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i) (mode : Fin 2 → ConstraintMode)
    (ha₀_symm : hc = .case2 → ∀ x y : V₀, a₀ x y = a₀ y x)
    (ha₀_nn : hc = .case2 → ∀ x : V₀, 0 ≤ a₀ x x)
    (haBody_symm : ∀ i x y, aBody i x y = aBody i y x)
    (haBody_nn : ∀ i x, 0 ≤ aBody i x x)
    (hinv : ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
      stressSeminormSq μC σn γ₀ h w ≤ C_inv * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody w)
    {u u_h : ProductDisp V₀ V} (hu_h : u_h ∈ discreteProductSubmodule Vh₀ Vh)
    (hu_sol : ∀ v ∈ discreteProductSubmodule Vh₀ Vh,
      formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u v = formL l₀ lBody v)
    (huh_sol : ∀ v ∈ discreteProductSubmodule Vh₀ Vh,
      formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h v = formL l₀ lBody v)
    {v_h : ProductDisp V₀ V} (hv_h : v_h ∈ discreteProductSubmodule Vh₀ Vh) :
    (1 / 2 - 3 * C_inv * γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody (u - u_h) +
        (1 / 2 : ℝ) *
          ∑ i : Fin 2,
            γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
              (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u -
                nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h) ≤
      (1 / 2 + 3 * C_inv * γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody (u - v_h) +
        (3 / 2 : ℝ) *
          ∑ i : Fin 2,
            (γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i ((u - v_h).snd i)) +
              γ₀ * meshBoundaryNormSq (h i) (1 / 2)
                (jumpDisp μC jumpHybrid jumpBody i (u - v_h))) := by
  let Wh := discreteProductSubmodule Vh₀ Vh
  let e := u - u_h
  let θ := u - v_h
  let e_h := v_h - u_h
  have he_h : e_h ∈ Wh := Wh.sub_mem hv_h hu_h
  have he_split : e = θ + e_h := by dsimp [e, θ, e_h]; abel
  have hgal := galerkin_orthogonality μC hc a₀ aBody l₀ lBody Vh₀ Vh σn jumpHybrid jumpBody ρ γ₀ h
    mode hu_sol huh_sol e_h he_h
  have hmono_b := formB_monotonicity μC σn jumpHybrid jumpBody ρ hγ hh mode u u_h
  have he_a_sq : activeEnergyNormSq hc a₀ aBody e = activeFormA hc a₀ aBody e e := rfl
  have hsplit_eq :
      activeFormA hc a₀ aBody e e + formB μC σn jumpHybrid jumpBody ρ γ₀ h mode u e -
          formB μC σn jumpHybrid jumpBody ρ γ₀ h mode u_h e =
        activeFormA hc a₀ aBody e θ + formB μC σn jumpHybrid jumpBody ρ γ₀ h mode u θ -
          formB μC σn jumpHybrid jumpBody ρ γ₀ h mode u_h θ +
          formC μC σn γ₀ h e e_h := by
    have ha_sp : activeFormA hc a₀ aBody e e =
        activeFormA hc a₀ aBody e θ + activeFormA hc a₀ aBody e e_h := by
      rw [← activeFormA_add_right, ← he_split]
    have hb1_sp : formB μC σn jumpHybrid jumpBody ρ γ₀ h mode u e =
        formB μC σn jumpHybrid jumpBody ρ γ₀ h mode u θ +
          formB μC σn jumpHybrid jumpBody ρ γ₀ h mode u e_h := by
      rw [← formB_add_right, ← he_split]
    have hb2_sp : formB μC σn jumpHybrid jumpBody ρ γ₀ h mode u_h e =
        formB μC σn jumpHybrid jumpBody ρ γ₀ h mode u_h θ +
          formB μC σn jumpHybrid jumpBody ρ γ₀ h mode u_h e_h := by
      rw [← formB_add_right, ← he_split]
    linarith [ha_sp, hb1_sp, hb2_sp, hgal]
  have ha_bound :
      activeFormA hc a₀ aBody e θ ≤
        (1 / 2 : ℝ) * activeEnergyNormSq hc a₀ aBody e +
          (1 / 2 : ℝ) * activeEnergyNormSq hc a₀ aBody θ := by
    have hcs := (le_abs_self (activeFormA hc a₀ aBody e θ)).trans
      (abs_activeFormA_le hc a₀ aBody ha₀_symm ha₀_nn haBody_symm haBody_nn e θ)
    have hy : activeEnergyNorm hc a₀ aBody e * activeEnergyNorm hc a₀ aBody θ ≤
        (1 / 2 : ℝ) * activeEnergyNorm hc a₀ aBody e ^ 2 +
          (1 / 2 : ℝ) * activeEnergyNorm hc a₀ aBody θ ^ 2 := by
      nlinarith [sq_nonneg (activeEnergyNorm hc a₀ aBody e - activeEnergyNorm hc a₀ aBody θ)]
    rw [activeEnergyNorm_sq hc a₀ aBody ha₀_nn haBody_nn e,
      activeEnergyNorm_sq hc a₀ aBody ha₀_nn haBody_nn θ] at hy
    exact hcs.trans hy
  have hb_bound := formB_sub_young_bound μC σn jumpHybrid jumpBody ρ hγ hh mode u u_h θ
  have hc_bound :
      formC μC σn γ₀ h e e_h ≤
        (1 / 2 : ℝ) * stressSeminormSq μC σn γ₀ h θ +
          3 * C_inv * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody θ +
          3 * C_inv * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody e := by
    have hc_sp : formC μC σn γ₀ h e e_h = formC μC σn γ₀ h θ e_h + formC μC σn γ₀ h e_h e_h := by
      rw [← formC_add_left, ← he_split]
    have hc_cs := (le_abs_self (formC μC σn γ₀ h θ e_h)).trans
      (abs_formC_le μC σn hγ hh θ e_h)
    have hy : stressSeminorm μC σn γ₀ h θ * stressSeminorm μC σn γ₀ h e_h ≤
        (1 / 2 : ℝ) * stressSeminorm μC σn γ₀ h θ ^ 2 +
          (1 / 2 : ℝ) * stressSeminorm μC σn γ₀ h e_h ^ 2 := by
      nlinarith [sq_nonneg (stressSeminorm μC σn γ₀ h θ - stressSeminorm μC σn γ₀ h e_h)]
    have hnn_γ : 0 ≤ γ₀ := hγ.le
    have hnn_h : ∀ i, 0 ≤ h i := fun i ↦ (hh i).le
    rw [stressSeminorm_sq μC hnn_γ hnn_h σn θ, stressSeminorm_sq μC hnn_γ hnn_h σn e_h] at hy
    have heh_eq : formC μC σn γ₀ h e_h e_h = stressSeminormSq μC σn γ₀ h e_h := rfl
    have hc_inv := hinv e_h he_h
    have heh_split : e_h = e + (-θ) := by rw [he_split]; abel
    have htri := activeEnergyNormSq_add_le hc a₀ aBody ha₀_symm ha₀_nn haBody_symm haBody_nn e (-θ)
    rw [← heh_split, activeEnergyNormSq_neg] at htri
    have hmul_tri : (3 / 2 : ℝ) * (C_inv * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody e_h) ≤
        3 * C_inv * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody θ +
          3 * C_inv * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody e := by
      have hpos : 0 ≤ (3 / 2 : ℝ) * (C_inv * γ₀⁻¹) := by positivity
      linarith [mul_le_mul_of_nonneg_left htri hpos]
    linarith [hc_sp, hc_cs, hy, heh_eq, hc_inv, hmul_tri]
  obtain ⟨hc_θ_bound, hDS_bound⟩ :=
    nitscheStressDeriv_boundary_bound μC σn jumpHybrid jumpBody hγ hh θ
  linarith [hmono_b, he_a_sq, hsplit_eq, ha_bound, hb_bound, hc_bound, hc_θ_bound, hDS_bound]

/-- Best approximation estimate: for any `u ∈ W` solving `A(u, v) = l(v) ∀ v ∈ W_h`
and any `u_h ∈ W_h` solving `A(u_h, v) = l(v) ∀ v ∈ W_h`, if the inverse bound
`‖w‖_c^2 ≤ C * γ₀⁻¹ * ‖w‖_a^2` holds on `W_h` with `6 * C < γ₀`, then for every `v_h ∈ W_h`,
`‖u - u_h‖_a^2 + ∑ i, γ₀⁻¹ * ‖S_i(u) - S_i(u_h)‖_{H_h^{-1/2}}^2` is bounded by an explicit
mesh-independent multiple of
`(1 + γ₀⁻¹) * ‖u - v_h‖_a^2 + ∑ i, (γ₀⁻¹ * ‖σ_n(u_i - v_{h,i})‖_{H_h^{-1/2}}^2 +
  γ₀ * ‖[u_n - v_{h,n}]_i‖_{H_h^{1/2}}^2)`. -/
theorem best_approximation_estimate (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ C_inv : ℝ}
    (hγ : 0 < γ₀) (hC_nn : 0 ≤ C_inv) (hC_lt : 6 * C_inv < γ₀)
    {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i) (mode : Fin 2 → ConstraintMode)
    (ha₀_symm : hc = .case2 → ∀ x y : V₀, a₀ x y = a₀ y x)
    (ha₀_nn : hc = .case2 → ∀ x : V₀, 0 ≤ a₀ x x)
    (haBody_symm : ∀ i x y, aBody i x y = aBody i y x)
    (haBody_nn : ∀ i x, 0 ≤ aBody i x x)
    (hinv : ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
      stressSeminormSq μC σn γ₀ h w ≤ C_inv * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody w)
    {u u_h : ProductDisp V₀ V} (hu_h : u_h ∈ discreteProductSubmodule Vh₀ Vh)
    (hu_sol : ∀ v ∈ discreteProductSubmodule Vh₀ Vh,
      formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u v = formL l₀ lBody v)
    (huh_sol : ∀ v ∈ discreteProductSubmodule Vh₀ Vh,
      formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h v = formL l₀ lBody v)
    {v_h : ProductDisp V₀ V} (hv_h : v_h ∈ discreteProductSubmodule Vh₀ Vh) :
    activeEnergyNormSq hc a₀ aBody (u - u_h) +
        ∑ i : Fin 2,
          γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u -
              nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h) ≤
      (max (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ 2) *
        (max (1 + 3 * C_inv) 2 *
          ((1 + γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody (u - v_h) +
            ∑ i : Fin 2,
              (γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i ((u - v_h).snd i)) +
                γ₀ * meshBoundaryNormSq (h i) (1 / 2)
                  (jumpDisp μC jumpHybrid jumpBody i (u - v_h))))) := by
  let e := u - u_h
  let θ := u - v_h
  have hkick := best_approximation_kickback_bound μC hc a₀ aBody l₀ lBody Vh₀ Vh σn jumpHybrid
    jumpBody ρ hγ hC_nn hh mode ha₀_symm ha₀_nn haBody_symm haBody_nn hinv hu_h hu_sol huh_sol hv_h
  have hcoeff_pos : 0 < 1 / 2 - 3 * C_inv * γ₀⁻¹ := by
    have : 3 * C_inv * γ₀⁻¹ < 1 / 2 := by
      calc
        3 * C_inv * γ₀⁻¹ < (γ₀ / 2) * γ₀⁻¹ :=
          mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hγ)
        _ = 1 / 2 := by field_simp [hγ.ne']
    linarith
  have hmin_pos : 0 < min (1 / 2 - 3 * C_inv * γ₀⁻¹) (1 / 2) :=
    lt_min hcoeff_pos (by norm_num)
  have hmin_le :
      min (1 / 2 - 3 * C_inv * γ₀⁻¹) (1 / 2) *
          (activeEnergyNormSq hc a₀ aBody e +
            ∑ i : Fin 2,
              γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
                (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u -
                  nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h)) ≤
        (1 / 2 - 3 * C_inv * γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody e +
          (1 / 2 : ℝ) *
            ∑ i : Fin 2,
              γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
                (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u -
                  nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h) := by
    have he_nn : 0 ≤ activeEnergyNormSq hc a₀ aBody e :=
      activeEnergyNormSq_nonneg hc a₀ aBody ha₀_nn haBody_nn e
    have hb_nn : 0 ≤ ∑ i : Fin 2,
        γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
          (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u -
            nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h) :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (inv_nonneg.mpr hγ.le) (meshBoundaryNormSq_nonneg (hh i).le _ _)
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) he_nn)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hb_nn)
  have hinv_min :
      (min (1 / 2 - 3 * C_inv * γ₀⁻¹) (1 / 2))⁻¹ = max (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ 2 := by
    rcases le_total (1 / 2 - 3 * C_inv * γ₀⁻¹) (1 / 2) with hle | hle
    · rw [min_eq_left hle, max_eq_left]
      calc
        (2 : ℝ) = (1 / 2 : ℝ)⁻¹ := by norm_num
        _ ≤ (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ := inv_anti₀ hcoeff_pos hle
    · rw [min_eq_right hle, show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, max_eq_right]
      calc
        (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hle
        _ = 2 := by norm_num
  have hrhs_clean :
      (1 / 2 + 3 * C_inv * γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody θ +
          (3 / 2 : ℝ) *
            ∑ i : Fin 2,
              (γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i (θ.snd i)) +
                γ₀ * meshBoundaryNormSq (h i) (1 / 2)
                  (jumpDisp μC jumpHybrid jumpBody i θ)) ≤
        max (1 + 3 * C_inv) 2 *
          ((1 + γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody θ +
            ∑ i : Fin 2,
              (γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i (θ.snd i)) +
                γ₀ * meshBoundaryNormSq (h i) (1 / 2)
                  (jumpDisp μC jumpHybrid jumpBody i θ))) := by
    have hθ_nn : 0 ≤ activeEnergyNormSq hc a₀ aBody θ :=
      activeEnergyNormSq_nonneg hc a₀ aBody ha₀_nn haBody_nn θ
    have hsum_nn : 0 ≤ ∑ i : Fin 2,
        (γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i (θ.snd i)) +
          γ₀ * meshBoundaryNormSq (h i) (1 / 2) (jumpDisp μC jumpHybrid jumpBody i θ)) :=
      Finset.sum_nonneg fun i _ ↦
        add_nonneg (mul_nonneg (inv_nonneg.mpr hγ.le) (meshBoundaryNormSq_nonneg (hh i).le _ _))
          (mul_nonneg hγ.le (meshBoundaryNormSq_nonneg (hh i).le _ _))
    have h1 : 1 / 2 + 3 * C_inv * γ₀⁻¹ ≤ max (1 + 3 * C_inv) 2 * (1 + γ₀⁻¹) := by
      have hmax_ge1 : 1 + 3 * C_inv ≤ max (1 + 3 * C_inv) 2 := le_max_left _ _
      have hγ_nn : 0 ≤ γ₀⁻¹ := inv_nonneg.mpr hγ.le
      nlinarith
    have h2 : (3 / 2 : ℝ) ≤ max (1 + 3 * C_inv) 2 := le_trans (by norm_num) (le_max_right _ _)
    rw [mul_add, ← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right h1 hθ_nn) (mul_le_mul_of_nonneg_right h2 hsum_nn)
  have hdiv :
      activeEnergyNormSq hc a₀ aBody e +
          ∑ i : Fin 2,
            γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
              (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u -
                nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h) ≤
        max (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ 2 *
          ((1 / 2 + 3 * C_inv * γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody θ +
            (3 / 2 : ℝ) *
              ∑ i : Fin 2,
                (γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i (θ.snd i)) +
                  γ₀ * meshBoundaryNormSq (h i) (1 / 2)
                    (jumpDisp μC jumpHybrid jumpBody i θ))) := by
    rw [← hinv_min, ← div_eq_inv_mul]
    exact (le_div_iff₀' hmin_pos).mpr (hmin_le.trans hkick)
  have hmax_nn : 0 ≤ max (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ 2 :=
    le_trans (by norm_num) (le_max_right _ _)
  exact hdiv.trans (mul_le_mul_of_nonneg_left hrhs_clean hmax_nn)

/-- Uniform best approximation estimate when `12 * C_inv ≤ γ₀`: the constant simplifies to
`4 * max (1 + 3 * C_inv) 2 ≤ 8 + 12 * C_inv`. -/
theorem best_approximation_estimate_uniform (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) {γ₀ C_inv : ℝ}
    (hγ : 0 < γ₀) (hC_nn : 0 ≤ C_inv) (hC_le : 12 * C_inv ≤ γ₀)
    {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i) (mode : Fin 2 → ConstraintMode)
    (ha₀_symm : hc = .case2 → ∀ x y : V₀, a₀ x y = a₀ y x)
    (ha₀_nn : hc = .case2 → ∀ x : V₀, 0 ≤ a₀ x x)
    (haBody_symm : ∀ i x y, aBody i x y = aBody i y x)
    (haBody_nn : ∀ i x, 0 ≤ aBody i x x)
    (hinv : ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
      stressSeminormSq μC σn γ₀ h w ≤ C_inv * γ₀⁻¹ * activeEnergyNormSq hc a₀ aBody w)
    {u u_h : ProductDisp V₀ V} (hu_h : u_h ∈ discreteProductSubmodule Vh₀ Vh)
    (hu_sol : ∀ v ∈ discreteProductSubmodule Vh₀ Vh,
      formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u v = formL l₀ lBody v)
    (huh_sol : ∀ v ∈ discreteProductSubmodule Vh₀ Vh,
      formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode u_h v = formL l₀ lBody v)
    {v_h : ProductDisp V₀ V} (hv_h : v_h ∈ discreteProductSubmodule Vh₀ Vh) :
    activeEnergyNormSq hc a₀ aBody (u - u_h) +
        ∑ i : Fin 2,
          γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u -
              nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h) ≤
      (8 + 12 * C_inv) *
        ((1 + γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody (u - v_h) +
          ∑ i : Fin 2,
            (γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i ((u - v_h).snd i)) +
              γ₀ * meshBoundaryNormSq (h i) (1 / 2)
                (jumpDisp μC jumpHybrid jumpBody i (u - v_h)))) := by
  have hC_lt : 6 * C_inv < γ₀ := by linarith
  have hbest := best_approximation_estimate μC hc a₀ aBody l₀ lBody Vh₀ Vh σn jumpHybrid
    jumpBody ρ hγ hC_nn hC_lt hh mode ha₀_symm ha₀_nn haBody_symm haBody_nn hinv hu_h hu_sol
    huh_sol hv_h
  have hq : (1 / 4 : ℝ) ≤ 1 / 2 - 3 * C_inv * γ₀⁻¹ := by
    have : 3 * C_inv * γ₀⁻¹ ≤ 1 / 4 := by
      calc
        3 * C_inv * γ₀⁻¹ ≤ (γ₀ / 4) * γ₀⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hγ.le)
        _ = 1 / 4 := by field_simp [hγ.ne']
    linarith
  have hinv_le4 : (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ ≤ 4 := by
    calc
      (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ ≤ (1 / 4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq
      _ = 4 := by norm_num
  have hmax1 : max (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ 2 ≤ 4 := max_le hinv_le4 (by norm_num)
  have hmax2 : max (1 + 3 * C_inv) 2 ≤ 2 + 3 * C_inv := max_le (by linarith) (by linarith)
  have hprod : max (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ 2 * max (1 + 3 * C_inv) 2 ≤ 8 + 12 * C_inv := by
    calc
      max (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ 2 * max (1 + 3 * C_inv) 2 ≤
          4 * (2 + 3 * C_inv) :=
        mul_le_mul hmax1 hmax2 (by norm_num) (by norm_num)
      _ = 8 + 12 * C_inv := by ring
  have hrhs_nn :
      0 ≤ (1 + γ₀⁻¹) * activeEnergyNormSq hc a₀ aBody (u - v_h) +
        ∑ i : Fin 2,
          (γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i ((u - v_h).snd i)) +
            γ₀ * meshBoundaryNormSq (h i) (1 / 2)
              (jumpDisp μC jumpHybrid jumpBody i (u - v_h))) :=
    add_nonneg
      (mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr hγ.le))
        (activeEnergyNormSq_nonneg hc a₀ aBody ha₀_nn haBody_nn _))
      (Finset.sum_nonneg fun i _ ↦ add_nonneg
        (mul_nonneg (inv_nonneg.mpr hγ.le) (meshBoundaryNormSq_nonneg (hh i).le _ _))
        (mul_nonneg hγ.le (meshBoundaryNormSq_nonneg (hh i).le _ _)))
  have hmul_assoc := hbest.trans_eq (mul_assoc _ _ _).symm
  exact hmul_assoc.trans (mul_le_mul_of_nonneg_right hprod hrhs_nn)

end Section3WellPosednessAndConvergence

end Papers.arxiv_2501_16882
